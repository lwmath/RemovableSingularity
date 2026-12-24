"""Verify the frozen sources, statements, dependencies and project kernel replay."""
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CHECKS = ROOT / 'scripts'
LIBRARY = 'RemovableSingularityLean'
REPORT = ROOT / '.verification'
COMMANDS = {
    'main': ('StableTheorem', '21831fd359eddbd9d2e0d934a7e0db980caeb2aebdb7adfcf45dd4e5a712be7d'),
    'topthm': ('MainTheorems', 'e4598b6084aa7a80300e4c38ffbe84d1a9a343c2e6cb3eae9bcf559dc9eb38f7'),
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def sources():
    # Use the same component ordering on case-sensitive and case-insensitive hosts.
    files = [Path(LIBRARY + '.lean'), *Path(LIBRARY).rglob('*.lean')]
    files.sort(key=lambda path: tuple(part.casefold() for part in path.parts))
    paths = files + [Path(f) for f in ('lake-manifest.json', 'lean-toolchain', 'lakefile.toml')]
    lines = ''.join(f'{digest(p)}  {p.as_posix()}\n' for p in paths)
    require(lines.encode() == (CHECKS / 'sources.sha256').read_bytes(), 'source inventory mismatch')
    imports = {}
    for p in files:
        text = p.read_text(encoding='utf-8')
        module = '.'.join(p.with_suffix('').parts)
        imports[module] = re.findall(
            r'^(?:public )?(?:meta )?import (?:all )?(RemovableSingularityLean(?:\.\w+)*)\s*$',
            text, re.M)
    seen, order = set(), []

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        for dependency in imports[name]:
            visit(dependency)
        order.append(name)

    visit(LIBRARY)
    require(set(imports[LIBRARY]) == seen - {LIBRARY} and seen == set(imports)
            and len(order) == 3256, 'incomplete library root')
    require(order[3246] == LIBRARY + '.StableRemoval.RadialLastEdge', 'replay order')
    for root, (file, expected) in COMMANDS.items():
        text = (Path(LIBRARY) / (file + '.lean')).read_text(encoding='utf-8')
        command = text[text.index('theorem ' + root):text.index('\n\nend ' + LIBRARY)] + '\n'
        require(hashlib.sha256(command.encode()).hexdigest() == expected, root)
    print('Source inventory, library imports and both command hashes match.', flush=True)
    return order


def pins():
    for package in json.loads(Path('lake-manifest.json').read_bytes())['packages']:
        path = Path('.lake/packages') / package['name']
        git = ['git', '-C', str(path)]
        actual = subprocess.check_output(git + ['rev-parse', 'HEAD']).decode().strip()
        require(actual == package['rev'], f'wrong revision at {path}')
        require(not subprocess.check_output(git + ['status', '--porcelain', '-uno']),
                f'local dependency edits at {path}')


def artifacts(order):
    result = {}
    for m in order:
        base = Path('.lake/build/lib/lean').joinpath(*m.split('.'))
        for ext in ('.olean', '.olean.server', '.olean.private'):
            path = base.with_suffix(ext)
            result[path] = digest(path)
    return result


def probe(name, log, *args):
    print(f'Running {log}', flush=True)
    with tempfile.TemporaryDirectory(dir=REPORT) as temp:
        path = Path(temp) / (name + '.lean')
        path.write_bytes((CHECKS / (name + '.lean.in')).read_bytes())
        cmd = ['lake', 'env', 'lean', '-j1', '-DwarningAsError=true']
        if name != 'Consumer':
            cmd.append('--run')
        dest = REPORT / (log + '.tsv')
        with dest.open('wb') as out:
            subprocess.run([*cmd, str(path), *map(str, args)], stdout=out, check=True)
    return dest.read_text(encoding='utf-8-sig').splitlines()


def check_graph(lines):
    direct = {
        'diskDirichletL4': {'comparison_correction'},
        'diskExtension': {'comparison_from_circle'},
        'diskSchauder': {'comparison_classical'},
        'planarFluxHarnack': {'tube_wall_compare', 'tube_fixed_chain'},
        'planarFluxWeakHarnack': {'tube_wall_chain'},
        'compact_curve_formula': {'interior_level_bands'},
        'signed_bicollar': {'interior_level_bands'},
        'compact_surface_formula': {'superlevel_euler_bound'},
        'outward_index_formula': {'positive_critical_count'},
    }
    owners = {}
    edges, proofs, parameters = (collections.defaultdict(set) for _ in range(3))
    types = set()
    for line in lines:
        tag, name, target, *other = line.split('\t')
        if tag == 'DECL':
            require(name not in owners, name)
            owners[name] = target
        elif tag == 'PARAM':
            require(other[-1] == 'true', f'unused binder in {name}')
            parameters[name].add(target)
        else:
            require(tag in ('type', 'proof', 'ctor'), tag)
            edges[name].add(target)
            if tag == 'proof':
                proofs[name].add(target)
            if tag == 'type':
                types.add((name, target))
    props = set().union(*parameters.values())

    def short(name):
        return name.split('.')[-1]

    require(len(props) == 9 and set(map(short, props)) == set(direct), 'classical inputs')
    require({(n, v) for n, v in types if v in props} ==
            {(n, v) for n in parameters for v in parameters[n]}, 'binder coverage')
    union = set()
    counts = {}
    for theorem, provider, count in [('main', 'StableRemoval.stable_extension', 5),
                                     ('topthm', 'FiniteGenus.finite_genus_extension', 7)]:
        root = LIBRARY + '.' + theorem
        require(LIBRARY + '.' + provider in proofs[root], root)
        seen, todo = set(), [root]
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            require(name in owners, name)
            seen.add(name)
            todo.extend(edges[name])
        union.update(seen)
        require(len(parameters[root]) == count and
                set().union(*(parameters[n] for n in seen)) == parameters[root], root)
        for proposition in sorted(parameters[root]):
            users = {n for n in seen if proposition in parameters[n]}
            ends = {short(n) for n in users if not proofs[n] & users}
            require(ends == direct[short(proposition)], f'{root} applications {ends}')
            print(theorem, short(proposition), len(users), sorted(ends))
        names = ('\n'.join(sorted(seen)) + '\n').encode()
        (REPORT / (theorem + '-closure.txt')).write_bytes(names)
        counts[theorem] = len(seen)
        print(theorem, len(seen), len({owners[n] for n in seen}), hashlib.sha256(names).hexdigest())
    require(union == set(owners), 'unreachable graph entries')
    print('Project union', len(owners), len(set(owners.values())))
    return counts


def replay(order, total):
    path = REPORT / 'modules.txt'
    path.write_bytes(('\n'.join(order) + '\n').encode())
    count = 0
    for name, lo, hi in [('prefix', 0, 3246), ('edge', 3246, 3247), ('last', 3247, 3256)]:
        lines = (probe('SourceReplay', name) if name == 'edge'
                 else probe('Segment', name, path, lo, hi))
        data = [line.split('\t') for line in lines]
        for tag in ('BEGIN', 'REPLAY'):
            require([r[1] for r in data if r[0] == tag] == order[lo:hi], name)
        if name == 'last':
            roots = [['ROOT', LIBRARY + '.' + n] for n in COMMANDS]
            require(data[-3:-1] == roots, 'missing replayed roots')
        if name == 'edge':
            steps = [r[1] for r in data if r[0] == 'STEP']
            require(steps == [r[1] for r in data if r[0] == 'OK'] and
                    len(steps) == len(set(steps)) == 28, 'edge replay')
        dups = collections.Counter(r[1] for r in data if r[0] == 'DUP')
        new = 0
        for row in data:
            if row[0] == 'REPLAY':
                _, module, size, added = row
                require(int(size) - int(added) == dups[module], module)
                new += int(added)
        require(data[-1] == ['DONE', str(hi-lo), str(new), str(sum(dups.values()))], name)
        count += new
        print(name, lines[-1])
    require(count == total, 'replay count mismatch')


def main():
    os.chdir(ROOT)
    for var in ['LEAN_PATH', 'LEAN_SRC_PATH']:
        os.environ.pop(var, None)
    os.environ['LEAN_NUM_THREADS'] = '1'
    order = sources()
    pins()
    REPORT.mkdir(exist_ok=True)
    before = artifacts(order)
    consumer = probe('Consumer', 'consumer')
    for line in consumer:
        print(line)
    for theorem in COMMANDS:
        prefix = f"'{LIBRARY}.{theorem}' depends on axioms: "
        rows = [line for line in consumer if line.startswith(prefix)]
        require(len(rows) == 1 and set(rows[0][len(prefix):].strip('[]').split(', ')) ==
                {'propext', 'Classical.choice', 'Quot.sound'}, theorem)
    counts = check_graph(probe('Graph', 'graph'))
    closure = probe('FullClosure', 'closure')
    names = [line.split('\t')[1] for line in closure if line.startswith('NAME\t')]
    require(len(names) == len(set(names)) == 36258, 'project census')
    counts['all'] = len(names)
    walks = {}
    for line in closure:
        if line.startswith('WALK\t'):
            print(line)
            fields = line.split('\t')
            walks[fields[1]] = int(fields[2])
    require(counts == walks, 'inconsistent traversals')
    replay(order, len(names))
    require(before == artifacts(order), 'artifacts changed during verification')
    pins()
    sources()
    print('Checks passed for both conditional theorems.')


if __name__ == '__main__':
    require(sys.version_info >= (3, 11), 'Python 3.11 or newer required')
    main()
