"""Compare the PDF text with the Lean declarations and the two witness files."""
from pathlib import Path
from hashlib import sha256
import re
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT/'formal'/'lean'


def require(test, label):
    if not test:
        raise SystemExit('FAIL ' + label)


def source(module, start, end):
    s = (LEAN/(module+'.lean')).read_text()
    a = s.index(start)
    return s[a:s.index(end, a)].strip()


def compact(text):
    return ' '.join(text.split())


def check():
    doc = PdfReader(ROOT/'output/pdf/binary-edit-12-5.pdf',strict=True)
    manuscript = (ROOT/'paper/manuscript.md').read_text()
    require(len(doc.pages)==9 and doc.metadata.author=='kter1', 'edition and author')
    require(doc.metadata.title==manuscript.splitlines()[0][2:], 'title')
    texts = [p.extract_text() for p in doc.pages]
    words = (ROOT/'code16.txt').read_text().splitlines()
    require(len(words)==16 and len(set(words))==16 and
            words==(ROOT/'formal/code16.txt').read_text().splitlines() and
            words==re.findall(r'(?<![01])[01]{12}(?![01])',texts[0]),'construction')
    print('PASS all 16 PDF words match both input files in order')
    for code in (source('Lower','abbrev Word','theorem edit_complement'),
                 source('Reduction','def compatible','def flip'),
                 source('Exact','theorem binary_edit_12_5',' :=')):
        require(compact(code) in compact(texts[6]), 'Lean excerpt in PDF')
        require(compact(code) in compact(manuscript), 'Lean excerpt in manuscript')
    print('PASS definition and theorem excerpts match the Lean sources up to whitespace')
    for index,expected in [(2,'max(1, 9 - k)'),(2,'Q intersect N(v)'),(4,'python3 -B lean/verify.py --example'),
                           (5,'cc -O3 -pthread -DN=12 verification/indep12.c -o indep12'),
                           (7,'sh formal/verify.sh 6'),(8,'github.com/kter1/binary-edit-12-5')]:
        require(expected in texts[index],expected)
    logs = ['logs/release.txt','verification/linux.log','verification/run17.log',
            'verification/run17-1.0.1.log','verification/prefix16.log','verification/controls.log',
            'formal/search.log','formal/verification.log']
    require(re.findall(r'^[a-f0-9]{64}$',texts[8],re.M)==
            [sha256((ROOT/p).read_bytes()).hexdigest() for p in logs],'log digests')
    uris=set()
    for page in doc.pages:
        for ref in page.get('/Annots',[]):
            a=ref.get_object()
            require(a['/Subtype']=='/Link' and a['/A']['/S']=='/URI','link type')
            uris.add(str(a['/A']['/URI']))
    require(uris==set(re.findall(r'\]\((https?://[^)]+)\)',manuscript)),'PDF destinations')
    print(f'PASS 9 pages, selected commands, 8 log digests and {len(uris)} link destinations')


if __name__=='__main__':
    check()
