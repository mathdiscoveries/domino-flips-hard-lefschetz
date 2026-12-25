#!/usr/bin/env python3
"""Rerun the dual-prime rank checks of inputs/c99_rank_records.json.

For each board this script builds the lattice and the cover weights with the
paper's own compute.py, writes them in the input format of modp_rank.c and
modp_env.c, runs the program that the record names at the two recorded
primes, and compares every recorded number. It was written for this folder;
the original script that wrote the inputs is not part of the paper's files.

usage: python3 frontier.py [-b 3x4,4x6] [-j 4] [-p PAPER_FOLDER]
Exit status: 0 every board agrees with the record; 1 a difference.
"""

# Standard Library
import argparse
import json
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
SETS = (('udip_utc_boards', ('dip', 'tc'), ('udip', 'utc')),
        ('usdx_boards', ('sdx',), ('usdx',)))


def one(job):
    paper, bins, name, rec, kind, key = job
    sys.path.insert(0, str(paper))
    # First Party
    import compute
    lat = compute.build_lattice(*map(int, name.split('x')))
    weight = compute.make_weight_fn(lat, kind)
    ws = [weight(*e) for e in lat['edges']]
    seen = {'tilings': len(lat['ideals']), 'height': lat['height'],
            'edges': len(ws), key + '_weight_range': [min(ws), max(ws)]}
    text = (f"{len(lat['ideals'])} {lat['height']} {len(ws)}\n"
            + ' '.join(map(str, lat['ranks'])) + '\n'
            + ''.join(f'{u} {v} {w}\n'
                      for (u, v, _), w in zip(lat['edges'], ws)))
    env = rec['mode'] != 'hl'
    good, said = [], []
    for p in rec[key + '_pass_primes']:
        cmd = [str(bins / ('modp_env' if env else 'modp_rank')), '-p', str(p)]
        out = subprocess.run(cmd + ([] if env else ['-m', 'hl']), input=text,
                             capture_output=True, text=True)
        said.append(out.stdout.strip().splitlines()[-1:])
        if out.returncode == 0 and 'FAIL ' not in out.stdout:
            good.append(p)
    seen[key + '_pass_primes'] = good
    bad = {k: (v, rec[k]) for k, v in seen.items() if rec[k] != v}
    return name, kind, bad, said


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('-b', '--boards', help='comma-separated; default all')
    ap.add_argument('-j', '--jobs', type=int, default=4)
    ap.add_argument('-p', '--paper', type=Path, default=HERE.parent,
                    help='the folder with compute.py and inputs/')
    args = ap.parse_args()
    paper = args.paper.resolve()
    doc = json.loads((paper / 'inputs/c99_rank_records.json').read_text())
    want = set(args.boards.split(',')) if args.boards else None
    with tempfile.TemporaryDirectory() as tmp:
        for prog in ('modp_rank', 'modp_env'):
            subprocess.run(['cc', '-O2', '-std=c99', '-o', f'{tmp}/{prog}',
                            str(paper / f'inputs/{prog}.c')], check=True)
        jobs = [(paper, Path(tmp), name, rec, kind, key)
                for part, kinds, keys in SETS
                for name, rec in doc[part].items()
                if want is None or name in want
                for kind, key in zip(kinds, keys)]
        jobs.sort(key=lambda j: -j[3]['tilings'])
        bad = 0
        with ProcessPoolExecutor(args.jobs) as pool:
            for name, kind, diff, said in pool.map(one, jobs):
                bad += bool(diff)
                print(name, kind, 'DIFFERS ' + repr(diff) if diff else 'same',
                      said, flush=True)
    print(f'{len(jobs)} checks, {bad} differ from the record')
    return 1 if bad or not jobs else 0


if __name__ == '__main__':
    sys.exit(main())
