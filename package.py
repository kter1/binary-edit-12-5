"""Create a deterministic zip with a fresh internal SHA256SUMS. No external actions."""
import argparse
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parent
NAME = 'binary-edit-12-5-2.0.1'
FILES = """
.gitattributes .gitignore CHANGELOG.md LICENSE.md LICENSES/CC-BY-4.0.txt LICENSES/MIT.txt
CITATION.cff README.md audit.cpp check.py code16.txt crosscheck.cpp method.md
package.py pilot.cpp reproduce.py search.cpp test_graphs.py
benchmark/README.md benchmark/Replay.lean benchmark/branch.py
benchmark/export.cpp benchmark/verify_graph.py benchmark/results.txt
lean/Branch.lean lean/Geometry.lean lean/LOWER.md lean/Lower.lean lean/OneLeaf.lean
lean/README.md lean/Reduction.lean lean/lean-toolchain lean/verify.py
logs/audit.txt logs/controls.txt logs/lean.txt logs/lean-example.txt logs/prefix.txt
logs/release.txt logs/reproduction.txt logs/review.txt logs/suffix.txt
output/pdf/binary-edit-12-5.pdf paper/manuscript.md paper/render.py paper/check_pdf.py
verification/short.py verification/partitions.py verification/plain.cpp
verification/branch_order.cpp
verification/test_pruning.py verification/check_extra.py verification/controls.log
verification/prefix16.log verification/prefix16-witness.txt
verification/README.md verification/check_logs.py verification/indep12.c
verification/linux-run.txt verification/linux-parts.tsv
verification/linux.log verification/rc1-SHA256SUMS verification/run17.log
verification/run17-1.0.1.log verification/test_indep12.py
formal/README.md
formal/STATUS.md
formal/assemble.py
formal/audit.py
formal/sample_macos.sh
formal/sample_macos.log
formal/checks/Claim.lean
formal/code16.txt
formal/compile
formal/data/bans.txt
formal/data/order.txt
formal/lean/AllChunks.lean
formal/lean/Assemble.lean
formal/lean/Branch.lean
formal/lean/Controls.lean
formal/lean/Engine.lean
formal/lean/Evidence.lean
formal/lean/Exact.lean
formal/lean/Geometry.lean
formal/lean/Jobs.lean
formal/lean/Lower.lean
formal/lean/NativeTable.lean
formal/lean/Reduction.lean
formal/lean/Sound.lean
formal/lean/Validate.lean
formal/lean/lean-toolchain
formal/run.py
formal/search.log
formal/table
formal/verification.log
formal/verify.sh
""".split() + [f"formal/lean/Shard{i:03d}.lean" for i in range(256)]


def package(output):
    # A fixed list avoids collecting local experiments, build files or hidden folders.
    files = {}
    for name in sorted(FILES):
        path = ROOT / name
        if name in files or path.resolve() != path or not path.is_file():
            raise ValueError('invalid package input ' + name)
        files[name] = path.read_bytes()
        if not files[name]:
            raise ValueError('empty input ' + name)
    if not files['logs/release.txt'].endswith(
            b'PASS fresh prefix and suffix searches both exclude 17\n'):
        raise ValueError('missing full run')
    if b'PASS one concrete upper bound' not in files['logs/lean-example.txt']:
        raise ValueError('missing example check')
    if not files['verification/run17-1.0.1.log'].endswith(
            b'PASS source and executable SHA-256 unchanged\n'):
        raise ValueError('missing C rerun')
    if files['formal/code16.txt'] != files['code16.txt']:
        raise ValueError('formal witness mismatch')
    for name in ('Lower','Branch','Reduction','Geometry'):
        if files['formal/lean/'+name+'.lean'] != files['lean/'+name+'.lean']:
            raise ValueError('formal module mismatch ' + name)
    if not files['formal/verification.log'].endswith(
            b'PASS Edit12.binary_edit_12_5, full maximum 16, using native_decide\n'):
        raise ValueError('missing formal proof record')
    files['SHA256SUMS'] = ''.join(
        f'{sha256(data).hexdigest()}  {name}\n' for name, data in files.items()
    ).encode()
    with ZipFile(output, 'x') as archive:
        for name, data in sorted(files.items()):
            info = ZipInfo(NAME + '/' + name, date_time=(2026, 12, 15, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(output) as archive:
        if len(archive.infolist()) != len(files):
            raise ValueError('archive inventory mismatch')
        for name, data in files.items():
            if archive.read(NAME + '/' + name) != data:
                raise ValueError('archive mismatch ' + name)
    print(sha256(output.read_bytes()).hexdigest(), output.name)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='new zip file to create')
    package(parser.parse_args().output)
