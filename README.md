# OEIS A226163: Zhi-Wei Sun's Legendre-Factorial Determinant Characterization (`Lean v4.36.0`)

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of **Zhi-Wei Sun's (2013)** determinant characterization for [OEIS A226163](https://oeis.org/A226163) from [`FormalConjectures/Oeis/226163.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/Oeis/226163.lean).

## Verified Public Theorems (`comparator.json`)

`comparator.json` directly verifies the following public theorem in `Solution.lean` against `Challenge.lean` (copied character-for-character alongside `OeisA226163.legendreMatrix` and `OeisA226163.a` from `FormalConjectures/Oeis/226163.lean` at `google-deepmind/formal-conjectures` commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`):

1. **`OeisA226163.conjecture`**: For every $n \ge 2$, letting $p_n = \mathrm{Nat.nth}\ \mathrm{Nat.Prime}\ (n - 1)$ denote the $n$-th prime and $m = (p_n - 1)/2$,
   $$a(n) := \det_{1 \le i, j \le m}\!\left[\left(\frac{i^2 - m!\, j}{p_n}\right)\right] = 0 \iff p_n \equiv 3 \pmod 4.$$

## Supporting Theorems in `OeisA226163Proofs.lean`

To discharge `OeisA226163.conjecture` in `Solution.lean`, the private proof module `OeisA226163Proofs.lean` establishes three supporting prime-level theorems (checked by Lean and `leanchecker --fresh Solution` as dependencies of `Solution.lean`, though not listed directly in `comparator.json`):

- **`OeisA226163Proofs.det_legendreMatrix_eq_zero_of_mod_four_eq_three`**: For every prime $p \equiv 3 \pmod 4$, reindexing columns via the folded square permutation $j \equiv s_k k^2 \pmod p$ produces a sign-modulated Legendre matrix $A_{i,k} = \left(\frac{i^2 - \delta_k k^2}{p}\right)$ with $\prod_k \delta_k = 1$. Splitting $2 A = (P + Q) + (P - Q)\,\mathrm{diag}(\delta)$ where $P_{i,k} = \left(\frac{i^2 - k^2}{p}\right)$ ($P^T = -P$) and $Q_{i,k} = \left(\frac{i^2 + k^2}{p}\right)$ ($Q^T = Q$, $PQ = QP$, $P - Q \equiv I_m \pmod 2$) yields the exact integer identity $(P - Q)\,\mathrm{diag}(\delta)\,(2A)^T = -(2A)(P - Q)$, forcing $\det A = 0$ since $m = (p-1)/2$ is odd and $\det(P - Q)$ is odd.
- **`OeisA226163Proofs.det_legendreMatrix_ne_zero_of_mod_four_eq_one`**: For every prime $p \equiv 1 \pmod 4$, Euler's criterion and Fermat's relation $(i^2)^m \equiv 1 \pmod p$ factor $(M \bmod p) = V B$ over $\mathbb{F}_p$, where polynomial root-counting and Wilson's identity $(m!)^2 \equiv -1 \pmod p$ prove $\det V \ne 0$ and $\det B \ne 0$ in $\mathbb{F}_p$, hence $\det M \not\equiv 0 \pmod p$.
- **`OeisA226163Proofs.det_legendreMatrix_eq_zero_iff`**: Combines both directions into $\det(\mathrm{legendreMatrix}\ p) = 0 \iff p \bmod 4 = 3$ for every prime $p \ge 3$.

## Build & Multi-Kernel Audit

```bash
lake exe cache get
LEAN_NUM_THREADS=4 lake build Challenge Solution Audit
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
# Linux 6-kernel bubblewrap audit:
lake comparator --paranoid --config comparator.json
```

Local `Challenge.lean` vs. `Solution.lean` declaration parity and standard axiom footprint (`[propext, Classical.choice, Quot.sound]`) are checked at compile time by `Audit.lean`.
