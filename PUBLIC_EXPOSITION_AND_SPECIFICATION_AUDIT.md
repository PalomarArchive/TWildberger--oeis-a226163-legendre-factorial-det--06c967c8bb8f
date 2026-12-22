# Public Exposition & Specification Audit — OEIS A226163 (`OeisA226163`)

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## 1. Problem Context & Historical Literature

Let $p_n$ denote the $n$-th prime ($p_1 = 2, p_2 = 3, p_3 = 5, \dots$). For $n \ge 2$, set $p = p_n \ge 3$ and $m = (p - 1)/2$. In [OEIS A226163](https://oeis.org/A226163) (August 13, 2013), **Zhi-Wei Sun** introduced the $m \times m$ integer determinant
$$a(n) = \det_{1 \le i, j \le m} \left[ \left(\frac{i^2 - m!\, j}{p}\right) \right]$$
(giving $a(2) = 0$, $a(3) = -1$, $a(4) = 0$, $a(5) = 0$, $a(6) = -8$, $a(7) = -72$, $a(8) = 0, \dots$) and conjectured that for every $n \ge 2$,
$$a(n) = 0 \iff p_n \equiv 3 \pmod 4.$$
The conjecture was noted as resolved in the OEIS Open benchmark project (T. Adamczewski, *OEIS Open: How many conjectures can language models turn into theorems?*, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941), 2026) and recorded in `google-deepmind/formal-conjectures` (`FormalConjectures/Oeis/226163.lean`).

## 2. Mathematical Proof Architecture (`OeisA226163Proofs.lean`)

Our proof avoids analytic Gauss/Jacobsthal sum estimates and matrix inversion over $\mathbb{Q}$, establishing both directions via elementary modular arithmetic, group-convolution symmetry on quadratic residues, and polynomial root counting over $\mathbb{F}_p$:

1. **Direction $p \equiv 3 \pmod 4 \implies \det(\mathrm{legendreMatrix}\ p) = 0$ (`det_legendreMatrix_eq_zero_of_mod_four_eq_three`):**
   - Because $p \equiv 3 \pmod 4$, $m = (p - 1)/2$ is **odd** and $-1$ is a quadratic nonresidue modulo $p$.
   - **Wilson's Half-Factorial Sign:** Pairing $j$ with $p - j$ in Wilson's theorem $(p - 1)! \equiv -1 \pmod p$ gives $(-1)^m (m!)^2 \equiv -1 \pmod p$, hence $(m!)^2 \equiv 1 \pmod p$. Thus $m! \equiv c_0 \pmod p$ with $c_0 \in \{1, -1\}$, and $\left(\frac{m!}{p}\right) = \left(\frac{c_0}{p}\right) = c_0$.
   - **Folded Quadratic-Residue Column Permutation:** Folding each nonzero square $(k + 1)^2 \bmod p$ ($0 \le k < m$) into $\{1, \dots, m\}$ via $x \leftrightarrow p - x$ defines a bijection $\tau \in S_m$ and signs $s_k \in \{1, -1\}$ such that $\tau(k) + 1 \equiv s_k (k + 1)^2 \pmod p$ and $s_k = \left(\frac{\tau(k) + 1}{p}\right)$. Setting $\delta_k = c_0 s_k \in \{1, -1\}$, reindexing columns by $\tau$ transforms $M$ into
     $$A_{i, k} = \left(\frac{(i+1)^2 - \delta_k (k+1)^2}{p}\right), \qquad \text{with} \quad \prod_{k=0}^{m-1} \delta_k = c_0^m \prod_{j=1}^m \left(\frac{j}{p}\right) = c_0 \cdot \left(\frac{m!}{p}\right) = c_0^2 = 1.$$
   - **Commuting Skew/Symmetric Splitting over $\mathbb{Z}$:** Define $P_{i, k} = \left(\frac{(i+1)^2 - (k+1)^2}{p}\right)$ and $Q_{i, k} = \left(\frac{(i+1)^2 + (k+1)^2}{p}\right)$. Then:
     1. $P^T = -P$ and $Q^T = Q$;
     2. $P Q = Q P$, proved term-by-term via the involutive bijection $u_l = u_i u_j u_k^{-1}$ on the $m$-element set of nonzero squares $u_r = (r + 1)^2 \in \mathbb{F}_p^\times$;
     3. Modulo $2$, $P_{i, i} - Q_{i, i} = 0 - (\pm 1) \equiv 1 \pmod 2$ and $P_{i, k} - Q_{i, k} = (\pm 1) - (\pm 1) \equiv 0 \pmod 2$ for $i \ne k$, so $(P - Q) \equiv I_m \pmod 2$ and $\det(P - Q) \ne 0$ in $\mathbb{Z}$;
     4. $2 A = (P + Q) + (P - Q) D$ where $D = \mathrm{diag}(\delta)$ ($D^2 = I_m$, $D^T = D$, $\det D = 1$).
   - **Determinant Kill-Shot:** Using $P Q = Q P$ and $D^2 = I_m$ gives the exact integer matrix identity
     $$(P - Q) D (2 A)^T = -(2 A)(P - Q).$$
     Taking determinants with $m$ odd ($\det(-X) = - \det X$) and cancelling $\det(P - Q) \ne 0$ yields $\det(2 A) = -\det(2 A)$, so $2^m \det A = 0 \implies \det M = 0$.

2. **Direction $p \equiv 1 \pmod 4 \implies \det(\mathrm{legendreMatrix}\ p) \ne 0$ (`det_legendreMatrix_ne_zero_of_mod_four_eq_one`):**
   - Here $p \ge 5$ and $m = (p - 1)/2 \ge 2$ is **even**. By Euler's criterion, reducing $M$ modulo $p$ gives
     $$(M \bmod p)_{i, j} = (x_i + z_j)^m \in \mathbb{F}_p, \qquad x_i = (i + 1)^2,\quad z_j = -m!\,(j + 1).$$
   - Because $x_i^m = (i + 1)^{p - 1} = 1$ in $\mathbb{F}_p$, the binomial expansion of $(x_i + z_j)^m$ collapses the $k = m$ term into the $k = 0$ term, factoring $(M \bmod p) = V B$ into two $m \times m$ matrices over $\mathbb{F}_p$:
     $$V_{i, k} = x_i^k, \qquad B_{k, j} = \begin{cases} 1 + z_j^m & (k = 0), \\ \binom{m}{k} z_j^{m - k} & (1 \le k < m). \end{cases}$$
   - Any right null-vector of $V$ defines a polynomial of degree $< m$ vanishing at the $m$ distinct points $x_0, \dots, x_{m-1} \in \mathbb{F}_p$, so $\det V \ne 0$.
   - Any left null-vector $c$ of $B$ defines $Q(Z) = c_0 (1 + Z^m) + \sum_{k=1}^{m-1} c_k \binom{m}{k} Z^{m - k} \in \mathbb{F}_p[Z]$ vanishing at the $m$ distinct points $z_0, \dots, z_{m-1} \in \mathbb{F}_p$. If $c_0 = 0$, degree $< m$ forces $Q = 0$ and (since $p \nmid \binom{m}{k}$) $c = 0$. If $c_0 \ne 0$, $c_0^{-1} Q(Z) - \prod_{j=0}^{m-1} (Z - z_j)$ has degree $< m$ and $m$ distinct roots, so it vanishes identically; evaluating at $Z = 0$ gives $1 = \prod_{j=0}^{m-1} (-z_j) = (m!)^m \cdot m!$. Squaring yields $1 = (m!)^{p - 1} (m!)^2 = 1 \cdot (-1) = -1$ in $\mathbb{F}_p$ (by Wilson's relation $(m!)^2 \equiv -1 \pmod p$ for $p \equiv 1 \pmod 4$), impossible for $p \ge 5$. Hence $\det B \ne 0$, so $\det M \not\equiv 0 \pmod p$.

## 3. Specification Audit (`Challenge.lean`, `Solution.lean`, and Upstream Provenance)

1. **Character-for-Character Upstream Alignment (`e67fd72ee1f47cc0f1056536be90f642ba124d55`):** `OeisA226163.legendreMatrix`, `OeisA226163.a`, and `OeisA226163.conjecture` match `FormalConjectures/Oeis/226163.lean` at `google-deepmind/formal-conjectures` commit `e67fd72ee1f47cc0f1056536be90f642ba124d55` verbatim (note `Nat.nth Nat.Prime 0 = 2`, so `hn : 2 ≤ n` indexes $p_2 = 3, p_3 = 5, \dots$ via `Nat.nth Nat.Prime (n - 1)`).
2. **Private Proof Imports & Term-Mode Definitions:** `Challenge.lean` and `Solution.lean` share identical minimal `public import` headers and tactic-free definitions (`legendreMatrix`, `a`), while all proof-only Mathlib imports (`Polynomial`, `Wilson`, `NonsingularInverse`, `LegendreSymbol.Basic`) are private `import`s inside `OeisA226163Proofs.lean`.
3. **Multi-Layer Kernel & Parity Verification:** Verified by `Audit.lean` (compile-time declaration-skeleton parity and `{propext, Classical.choice, Quot.sound}` axiom audit), `check_comparator_parity.lean` (`0` constant AST mismatches between `Challenge` and `Solution`), and `leanchecker --fresh Solution`.
