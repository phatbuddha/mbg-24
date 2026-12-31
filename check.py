#!/usr/bin/env python3
"""Verify the explicit B(24) <= 36 certificate (Python standard library only)."""
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(cert):
    n = cert['n']
    require(type(n) is int and n == 24, 'Expected 24 vertices')
    vertices = set(range(n))
    edges = set()
    for u, v in cert['edges']:
        require(type(u) is int and type(v) is int and
                u in vertices and v in vertices and u != v, 'Invalid edge')
        edge = frozenset((u, v))
        require(edge not in edges, 'Duplicate edge')
        edges.add(edge)
    require(len(edges) == 36, 'Expected 36 edges')
    schedules = cert['schedules']
    require(set(schedules) == {str(v) for v in vertices}, 'Invalid source set')
    calls = 0
    for s in range(n):
        rounds = schedules[str(s)]
        require(len(rounds) == 5, f'Source {s}: expected five rounds')
        informed = {s}
        for r, round_calls in enumerate(rounds, 1):
            used, new = set(), set()
            for u, v in round_calls:
                where = f'Source {s}, round {r}, call {u}->{v}'
                require(type(u) is int and type(v) is int and
                        u in vertices and v in vertices, f'{where}: invalid vertex')
                require(frozenset((u, v)) in edges, f'{where}: not an edge')
                require(u in informed and v not in informed, f'{where}: invalid timing')
                require(u not in used and v not in used, f'{where}: endpoint reused')
                used.update((u, v))
                new.add(v)
                calls += 1
            informed.update(new)
        require(informed == vertices, f'Source {s}: not all vertices informed')
    require(calls == n * (n - 1), 'Incorrect call count')
    print(f'VERIFIED: {n} vertices, {len(edges)} edges, {n} sources, {calls} calls')


if __name__ == '__main__':
    path = Path(__file__).with_name('cert_24_36.json')
    verify(json.loads(path.read_text(encoding='utf-8')))
