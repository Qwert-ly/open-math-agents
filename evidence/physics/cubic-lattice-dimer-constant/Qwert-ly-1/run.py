#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Matrix product lower certificate for cubic dimers.

Adapted from Ajaypal260 #284763, commit f24174d3d20d80fbd008f8c3cc0c7a1423fca18e,
and the earlier helical comparisons credited in README.md (Apache-2.0).
This version increases the trial dimension to 144, changes the projected
search and checks a data-dependent absolute-sum bound on integer products.
The lower endpoint is found by rational comparisons on a decimal grid.
"""

import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction as F

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import numpy as np

start = time.monotonic()


def log(*items):
    print(round(time.monotonic() - start, 2), *items, file=sys.stderr, flush=True)


MONO = F(94, 512)
PLANAR = F(595, 512)
HEIGHT = 8
N = 1 << HEIGHT
FULL = N - 1
ENDS = (1 << (HEIGHT - 1)) + 1


def require(condition):
    if not condition:
        raise ArithmeticError("certificate check failed")


def filling(mask):
    """Exact weights of coverings internal to one z column."""
    if not mask:
        return F(1)
    first = mask & -mask
    rest = mask ^ first
    result = MONO * filling(rest) if first & ENDS else F(0)
    if rest & (2 * first):
        result += filling(rest ^ (2 * first))
    return result


FILL = [filling(i) for i in range(N)]
DEG = [(i & ENDS).bit_count() for i in range(N)]
SUBSETS = [np.array([i for i in range(N) if i & s == i]) for s in range(N)]


def union_product(a, b):
    """Disjoint subset convolution with matrix multiplication."""
    result = np.empty((N, a.shape[1], b.shape[2]), dtype=a.dtype)
    for s, parts in enumerate(SUBSETS):
        # Reversing the sorted submasks sends j to s xor j.
        left = a[parts[::-1]].transpose(1, 0, 2).reshape(a.shape[1], -1)
        result[s] = left @ b[parts].reshape(-1, b.shape[2])
    return result


# Numerical proposal only. The entire section can be replaced with any
# search giving symmetric integer arrays and a positive matrix witness.
ROOT = float(PLANAR) ** (np.array(DEG)[:, None, None] / 2)
MIX = np.array(
    [[0.0 if i & j else float(FILL[FULL ^ i ^ j]) for j in range(N)] for i in range(N)]
)


def act(g, x):
    return union_product(g[::-1], x)[::-1]


def joint(a, b):
    blocks = union_product(a, b)
    return (MIX @ blocks.reshape(N, -1)).reshape(blocks.shape)


def grow(u, v, rank, rng, extra):
    """One corner enlargement and projected eigensolve."""
    h = ROOT * u
    corner = joint(h * v, h)
    d = len(v)
    width = min(2 * rank, rank + 36, N * d)
    z = rng.standard_normal((N, d, width))
    for _ in range(extra + 1):
        y = (ROOT * act(corner, ROOT * z)).reshape(N * d, width)
        q = np.linalg.qr(y, mode="reduced")[0]
        del y
        z = q.reshape(N, d, width)
    reduced = q.T @ (ROOT * act(corner, ROOT * z)).reshape(N * d, width)
    eigen, vectors = np.linalg.eigh((reduced + reduced.T) / 2)
    keep = np.argsort(abs(eigen))[::-1][:rank]
    v = eigen[keep] / max(abs(eigen))
    w = (q @ vectors[:, keep]).reshape(N, d, -1) * ROOT
    t = act(joint(w.transpose(0, 2, 1), h), w) * ROOT
    u = t + t.transpose(0, 2, 1)
    return u / np.linalg.norm(u), v


def propose():
    rng = np.random.default_rng(44)
    a = np.ones((N, 1, 1))
    v = np.ones(1)
    for d, steps, extra in [
        (16, 6, 1),
        (32, 4, 1),
        (56, 4, 1),
        (88, 4, 1),
        (112, 3, 2),
        (144, 4, 2),
    ]:
        log("corner rank", d)
        for _ in range(steps):
            a, v = grow(a, v, d, rng, extra)
    h = ROOT * a
    b = (a * v).transpose(0, 2, 1) * v
    log("second trial")
    for _ in range(10):
        image = ROOT * act(joint(h, ROOT * b), h)
        b = image / np.linalg.norm(image)
    # Absorb the square roots into the integers, so the final local
    # numerator has no radicals. The absolute scales cancel separately.
    scale = 1 << 24
    ai = np.rint(h * scale).astype(np.int64)
    bi = np.rint((b + b.transpose(0, 2, 1)) * ROOT * (scale // 2)).astype(np.int64)
    # Recompute a norm witness using the quantized A.
    z = ai.astype(float) / scale / ROOT
    r = np.diag(v * v)
    for _ in range(47):
        t = np.sum(z @ r @ z, axis=0)
        q = np.linalg.norm(t)
        r = (t + t.T) * (0.5 / q)
    ri = np.rint(r * 2**53).astype(np.int64)
    limit = F(math.ceil((q + 1.0e-11) * scale**2 * 10**6), 10**6)
    return ai, bi, ri, limit


def positive(g):
    """Prove positivity using integer lower bounds on Schur complements."""
    require(g.dtype == object and np.array_equal(g, g.T))
    # Multiplying by a positive scalar reduces the relative rounding cost.
    g = g * (1 << 48)
    while len(g):
        pivot = g[0, 0]
        require(isinstance(pivot, int) and pivot > 0)
        if len(g) == 1:
            return
        v = g[1:, 0]
        # S = trailing block - v v^T / pivot. Floor entrywise, then pay
        # a diagonal correction for the norm of the symmetric rounding error.
        g = g[1:, 1:] + ((-v[:, None]) * v[None, :]) // pivot
        ix = np.arange(len(g))
        g[ix, ix] -= len(g)


def norm_certificate(a, r, limit):
    """All products here are arrays of arbitrary precision Python ints."""
    d = a.shape[1]
    r = r.astype(object)
    require(limit > 0)
    positive(r)
    terms = np.zeros((3, d, d), dtype=object)
    for i in range(N):
        h = a[i].astype(object)
        terms[DEG[i]] += h @ r @ h
    p, q = PLANAR.numerator, PLANAR.denominator
    e = p * p * terms[0] + p * q * terms[1] + q * q * terms[2]
    positive(r * (limit.numerator * p**2) - e * limit.denominator)


def rayleigh(a, b):
    """Exact quotient for the matrix product contraction."""
    d = a.shape[1]
    require(a.shape == b.shape == (N, d, d))
    for t in (a, b):
        require(t.dtype == np.int64 and np.array_equal(t, t.transpose(0, 2, 1)))
        require(t.min() >= -(1 << 24) and t.max() <= (1 << 24))
    # For each disjoint union and each left mask there is at most
    # one right mask. Bound all partial dot products, not just the sum.
    caps = [int(np.abs(t).max()) for t in a]
    absolute = d * sum(caps) * int(np.abs(b).max())
    require(absolute < 1 << 63)
    log("convolution absolute bound", absolute)
    x = union_product(a, b).astype(object)
    norm = F(0)
    for i in range(N):
        z = b[i].astype(object)
        norm += int(np.sum(z * z)) / PLANAR ** DEG[i]
    value = F(0)
    for s, parts in enumerate(SUBSETS):
        weight = FILL[FULL ^ s]
        if not weight:
            continue
        subtotal = 0
        for i in parts[: (len(parts) + 1) // 2]:
            j = s ^ i
            trace = int(np.sum(x[i] * x[j].T))
            subtotal += trace if i == j else 2 * trace
        value += weight * subtotal
    require(norm > 0 and value > 0)
    return value / norm


def slab():
    a, b, r, limit = propose()
    score = rayleigh(a, b)
    log("checking norm", float(score / limit))
    norm_certificate(a, r, limit)
    return score / limit


# Two-layer helical quotient. The new state is (swap(p), j union q, h).
def swap(x):
    return ((x & 1) << 1) | (x >> 1)


def gate():
    mat = np.zeros((4, 4, 4, 4), dtype=np.int64)
    for j, i, p, q in itertools.product(range(4), repeat=4):
        if (i & p) or ((i | p) & q) or (q & j):
            continue
        rest = 3 ^ i ^ p ^ q
        f = PLANAR ** (p | q).bit_count() * (MONO ** rest.bit_count() + (rest == 3))
        n = f * (1 << 30)
        require(n.denominator == 1 and 0 <= n.numerator < 1 << 33)
        mat[j, i, swap(p), j | q] += n.numerator
    return mat.reshape(16, 16)


def turn(mat, source, out, *, certify=False):
    n = len(source) // 16
    src = source.reshape(16, n)
    dst = out.reshape(4, n, 4)
    batch = 1 << 15
    for start in range(0, n, batch):
        tile = src[:, start : start + batch]
        if certify:
            block = np.zeros_like(tile)
            for row, values in enumerate(mat):
                for col, value in enumerate(values):
                    if value:
                        block[row] += value * tile[col]
        else:
            block = mat @ tile
        dst[:, start : start + batch, :] = block.reshape(4, 4, -1).transpose(0, 2, 1)


def helical():
    mat = gate()
    q = np.ones(4**12, dtype=np.float32)
    image = np.empty_like(q)
    for i in range(330):
        if i == 185:
            q = q.astype(np.float64)
            image = np.empty_like(q)
        turn(mat.astype(q.dtype), q, image)
        image /= image[0]
        q, image = image, q
    del image
    x = np.rint(q * ((1 << 52) / q.max())).astype(np.int64)
    del q
    # Exact base-2^26 comparison, with the low digit carried by floor.
    base = 1 << 26
    require(x.min() > 0 and x.max() <= 1 << 52)
    require(mat.min() >= 0 and int(mat.sum(axis=1).max()) < 1 << 33)
    hi, lo = x // base, x % base
    yh, yl = np.empty_like(x), np.empty_like(x)
    turn(mat, hi, yh, certify=True)
    turn(mat, lo, yl, certify=True)
    mu = 0
    step = 1 << 17
    for i in range(0, len(x), step):
        s = slice(i, i + step)
        values = (yh[s].astype(float) * base + yl[s]) / x[s]
        mu = max(mu, int(np.ceil(np.max(values))) + 1)
    require(0 < mu < 1 << 33)
    for i in range(0, len(x), step):
        s = slice(i, i + step)
        require(np.all(yh[s] - hi[s] * mu <= (lo[s] * mu - yl[s]) // base))
    return F(mu, 1 << 30)


def exp_upper(x):
    require(0 < x < 3)
    term = total = F(1)
    for i in range(1, 61):
        term *= x / i
        total += term
    return total + term * x / 61 / (1 - x / 62)


def main():
    p = slab()
    log("Eight-layer base >=", p)
    c = helical()
    log("Two-layer base <=", c)
    # Strict proof using rational Taylor majorants only.
    grid = 10**9
    low, high = 440000000, 460000000
    while high - low > 1:
        mid = (high + low) // 2
        if exp_upper(F(6 * mid, grid)) <= p / c:
            low = mid
        else:
            high = mid
    require(exp_upper(F(6 * low, grid)) <= p / c)
    print(json.dumps({"interval": [str(F(low, grid)), "0.4576"]}))


if __name__ == "__main__":
    main()
