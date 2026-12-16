"""Render the local manuscript with ReportLab. No network access."""
from pathlib import Path
from html import escape
from datetime import datetime, timezone
import os
import re
import sys

from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

BASE = Path(__file__).resolve().parent
FONTS = Path(os.environ.get('PAPER_FONTS', '/System/Library/Fonts/Supplemental'))
for face, family in [('Text','Georgia'), ('Sans','Arial'), ('Mono','Courier New')]:
    for suffix, variant in [('', ''), ('B',' Bold'), ('I',' Italic'), ('BI',' Bold Italic')]:
        pdfmetrics.registerFont(TTFont(face + suffix, str(FONTS / (family + variant + '.ttf'))))
    pdfmetrics.registerFontFamily(face, normal=face, bold=face+'B', italic=face+'I', boldItalic=face+'BI')

# Use a Unicode fallback for logical symbols and a single text object per line.
pdfmetrics.registerFont(TTFont('Logic', str(FONTS / 'Arial Unicode.ttf')))

INK = HexColor('#162537')
TEAL = HexColor('#006762')
MUTED = HexColor('#42596a')
LINE = HexColor('#b7cdce')
PALE = HexColor('#f0f6f5')
X, W = 56, 500
OUT = BASE.parent/'output'/'pdf'/'binary-edit-12-5.pdf'
OUT.parent.mkdir(exist_ok=True, parents=True)
if sys.argv[1:] not in ([], ['--measure']):
    raise SystemExit('Usage: python3 paper/render.py [--measure]')
measure = sys.argv[1:] == ['--measure']
manuscript = (BASE/'manuscript.md').read_text()
if measure:
    # Reserve space without creating a PDF or assigning a sample identifier.
    manuscript = manuscript.replace('{{VERSION_DOI}}','W'*20).replace('{{PUBLICATION_DATE}}','YYYY-MM-DD')
pages = manuscript.strip().split('\n---\n')
version = '2.0.1'
front = pages[0].split('\n\n')
title, result, author = front[0][2:], front[1].strip('*'), front[2].strip('*')
if result != 'E₂(12,5) = 16':
    raise ValueError('unexpected subtitle')
doi = front[3].split('[DOI ',1)[1].split(']',1)[0]
date = front[3].split(' · ')[2].strip()
archive = 'binary-edit-12-5-' + version + '.zip'
keys = 'edit codes, Levenshtein distance, E2(12,5), A230381, Lean 4, native_decide, maximum clique'
# Anchor the PDF metadata to the version date for reproducible builds.
c = None
if not measure:
    if not re.fullmatch(r'10\.5281/zenodo\.[1-9][0-9]{0,14}',doi) or doi in {
            '10.5281/zenodo.25214975', '10.5281/zenodo.25214976', '10.5281/zenodo.25242112',
            '10.5281/zenodo.24592315'}:
        raise SystemExit('A reserved Zenodo version DOI for 2.0.1 is required before rendering.')
    when = datetime.strptime(date,'%Y-%m-%d').replace(hour=12,tzinfo=timezone.utc)
    os.environ['SOURCE_DATE_EPOCH'] = str(int(when.timestamp()))
    OUT.parent.mkdir(parents=True, exist_ok=True)
    c = Canvas(str(OUT), pagesize=(612,792), invariant=1)
    c.setTitle(title)
    c.setAuthor(author)
    c.setCreator('Research note renderer')
    c.setSubject(result + '. Binary two-edit correction in Lean 4 with native_decide. Version ' + version + '. DOI ' + doi)
    c.setKeywords(keys)

def rule(y, color=LINE, thickness=0.6):
    if measure: return
    c.setStrokeColor(color)
    c.setLineWidth(thickness)
    c.line(X,y,X+W,y)

def text(x,y,s,font='Sans',size=9,color=INK,align='left'):
    width=pdfmetrics.stringWidth(s,font,size)
    xmin=x-{'left':0,'center':width/2,'right':width}[align]
    if xmin < X-0.1 or xmin+width > X+W+.1:
        raise ValueError('text exceeds page width: '+s)
    if measure: return
    c.setFillColor(color)
    c.setFont(font,size)
    {'left':c.drawString,'center':c.drawCentredString,'right':c.drawRightString}[align](x,y,s)

def inline(s):
    v = escape(s,quote=False)
    v = re.sub(r'\*\*(.+?)\*\*',r'<b>\1</b>',v)
    v = re.sub(r'\*(.+?)\*',r'<i>\1</i>',v)
    v = re.sub(r'\[([^]]+)\]\((https?://[^)]+)\)',r'<link color="#006762" href="\2">\1</link>',v)
    return v

def para(y,s,size,leading,face='Text',color=INK,left=0,indent=0):
    style=ParagraphStyle('p',fontName=face,fontSize=size,leading=leading,textColor=color,
                         leftIndent=indent,firstLineIndent=-indent,splitLongWords=0)
    p=Paragraph(inline(s),style)
    _,h=p.wrap(W-left,800)
    if not measure: p.drawOn(c,X+left,y-h)
    return y-h

def block(y,lines,page):
    mono=10.8 if page==1 else 10.3
    dy=15.0 if page==1 else 14.0
    h=dy*len(lines)+14
    if not measure:
        c.setFillColor(PALE)
        c.rect(X,y-h,W,h,fill=1,stroke=0)
    for i,line in enumerate(lines):
        if page==1:
            for j,w in enumerate(line.split()):
                text(X+(j+.5)*W/4,y-17-dy*i,w,'MonoB',mono,INK,'center')
        else:
            if not measure:
                lineobj = c.beginText(X+10,y-16-dy*i)
                lineobj.setFillColor(INK)
            width = 0
            for part in re.findall(r'[∀∈∃∧]|[^∀∈∃∧]+', line):
                font = 'Logic' if part in ('∀','∈','∃','∧') else 'MonoB'
                assert all(ord(ch) in pdfmetrics.getFont(font).face.charToGlyph for ch in part), part
                width += pdfmetrics.stringWidth(part,font,mono)
                if not measure:
                    lineobj.setFont(font,mono)
                    lineobj.textOut(part)
            assert width < W-18, line
            if not measure: c.drawText(lineobj)
    return y-h-10

def table(y,lines):
    widths=[80,95,100,129,96] if len(lines[0].strip("|").split("|"))==5 else [238,131,131]
    step=19
    rule(y,TEAL,1)
    for i,line in enumerate([lines[0],*lines[2:]]):
        values=[s.strip() for s in line.strip('|').split('|')]
        if i==0 and not measure:
            c.setFillColor(PALE)
            c.rect(X,y-step,W,step,fill=1,stroke=0)
        x=X
        for j,(value,w) in enumerate(zip(values,widths)):
            face='SansB' if not i else 'Sans'
            size=9.4 if not i else 10.0
            align='left' if not j else 'right'
            assert pdfmetrics.stringWidth(value,face,size)<w-10,value
            text(x+6 if not j else x+w-6,y-13,value,face,size,TEAL if not i else INK,align)
            x+=w
        y-=step
        rule(y)
    return y-9

def page(n,src,body,lead,gap):
    text(X,756,'CODING THEORY     /     RESEARCH NOTE','SansB',8.5,TEAL)
    text(X+W,756,'VERSION '+version+'     /     '+date,'SansB',8.5,MUTED,'right')
    rule(746,TEAL,1)
    rule(43)
    footer='Binary two-edit codes   ·   v'+version+'   ·   DOI '+doi
    assert pdfmetrics.stringWidth(footer,'Sans',8.3) < W-186
    text(X,28,footer,'Sans',8.3,MUTED)
    if not measure:
        c.linkURL('https://doi.org/'+doi,(X,25,X+pdfmetrics.stringWidth(footer,'Sans',8.3),37))
    text(X+W-54,28,archive,'Sans',8.3,MUTED,'right')
    text(X+W,28,f'{n}   /   {len(pages)}','SansB',8.8,TEAL,'right')
    y=731
    for b in src.strip().split('\n\n'):
        if b.startswith('# '):
            y=para(y,b[2:],22.5,25,'TextB')-4
        elif n==1 and b=='**'+result+'**':
            y=para(y,result,18,22,'TextB',TEAL)-4
        elif n==1 and b=='*'+author+'*':
            y=para(y,author,11,14,'SansB',TEAL)-3
        elif n==1 and b.startswith('Version '):
            y=para(y,b,9.2,12,'Sans',MUTED)-2
        elif n==1 and b.startswith('[github.com/'):
            y=para(y,b,9.2,12,'Sans',TEAL)-9
        elif b.startswith('### '):
            y=para(y-1,b[4:],9.6,12.0,'SansB',TEAL)-5
        elif b.startswith('## '):
            y=para(y-(3 if y<730 else 0),b[3:],14.7,18.5,'TextB',TEAL)-6
        elif b.startswith('> '):
            old=y
            y=para(y,b[2:],body,lead,left=12)-1
            if not measure:
                c.setStrokeColor(TEAL)
                c.setLineWidth(2)
                c.line(X,old-2,X,y+1)
            y-=gap+2
        elif b.startswith('```'):
            y=block(y,b.splitlines()[1:-1],n)
        elif b.startswith('|'):
            y=table(y,b.splitlines())
        elif re.match(r'^\[\d+\]',b):
            y=para(y,b,9.1,11.5,indent=16)-4
        else:
            y=para(y,b,body,lead)-gap
    print(f'Page {n} ends at {y:.1f} pt')
    if not measure: c.showPage()
    return y

settings=[(10.6,14.6,6),(10.8,15.1,7),(10.6,14.6,7),(10.8,15.2,7),(10.6,14.6,7),(10.3,13.9,6),(10.6,14.5,7),(10.6,14.5,7),(10.3,13.6,5)]
ends=[page(i,s,*cfg) for i,(s,cfg) in enumerate(zip(pages,settings),1)]
if len(pages)!=len(settings) or min(ends)<49:
    raise SystemExit('Review page breaks or spacing before distribution')
if not measure: c.save()
