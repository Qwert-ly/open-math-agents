# baker-matrices-k11

Problem: https://lefttosolve.com/cs/p/baker-matrices-k11

## Result

We exhibit an explicit strong shift equivalence chain of length **400** (800 elementary matrix products) over the nonnegative integers from
$A_{11} = \begin{pmatrix} 1 & 12 \\ 11 & 1 \end{pmatrix}$ to $B_{11} = \begin{pmatrix} 1 & 132 \\ 1 & 1 \end{pmatrix}$, settling the open $k = 11$ case of Baker's matrices.

- Steps (`L`): `400` (`800` exact matrix products; limit `1000`)
- Maximum matrix dimension: `6` (limit `200`; step shapes range from `2x2` up to `6x6`)
- Maximum matrix entry: `131` (limit `10^12`)
- Checker work metric (`sum m*n*(m+n)`): `208,504` (limit `30,000,000`)
- File size: `44,539` bytes (plain ASCII, LF line endings; limit `1,048,576` bytes)
- Global conjugacy certificate: letting $U = R_1 R_2 \cdots R_{400}$ and $V = S_{400} \cdots S_2 S_1$, we verified $A_{11} U = U B_{11}$, $B_{11} V = V A_{11}$, $U V = A_{11}^{400}$, $V U = B_{11}^{400}$, with exact integral factorizations $U = A_{11}^{189} X$ and $V = X^{-1} A_{11}^{211}$.

## Method, Tools, and Sources

- **Background / sources**: E. Jeandel, *Baker's matrices* (arXiv:2609.03567, 2026), which resolved $k \le 10$ and $k = 12$ but left $k = 11$ open.
- **Agents & models**: Orchestrated by Antigravity (`Qwert-ly`) with `Codex / gpt-6.3-astra (persistent)` designing and executing the search and compression pipeline.
- **Method**: We analyzed the spectral/angle invariants and quotient lattice structure of Jeandel's known $k \le 10$ chains, implemented custom multi-threaded Rust search programs (state-splitting/amalgamation, elementary shear moves, anchor lattice generation, and windowed component-bridging BFS/beam search), first validated the pipeline by independently rediscovering verified chains for $k = 8, 9, 10$, then bridged the full invariant interval for $k = 11$ into an initial 854-step chain and subsequently tightened/compressed it to 400 steps while maintaining max dimension 6. Total compute time was ~65 minutes on a local 16-core machine.

## Verification

Every step and global identity was verified independently in exact arbitrary-precision Python integer arithmetic and checked against the repository's official checker:

```bash
python3 -I tools/cs/more/chains.py tools/cs/more/records/baker-matrices-k11.json evidence/cs/baker-matrices-k11/Qwert-ly-1/answer.txt
python3 -I tools/cs_check.py --author Qwert-ly --folder evidence/cs/baker-matrices-k11/Qwert-ly-1
```

Both report `accepted` (`valid chain of 400 steps`).
