/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic

/-!
# Proof Development for OEIS A226163 (`OeisA226163Proofs.lean`)

Proves Zhi-Wei Sun's 2013 characterization of the determinant of the $(p-1)/2 \times (p-1)/2$
Legendre-symbol factorial-shift matrix
$$M_{i, j} = \left(\frac{i^2 - ((p-1)/2)!\, j}{p}\right) \qquad (1 \le i, j \le (p-1)/2)$$
for every odd prime $p \ge 3$:

1. **Case $p \equiv 3 \pmod 4$ (`det_legendreMatrix_eq_zero_of_mod_four_eq_three`):**
   Setting $m = (p-1)/2$ (odd) and $C = m!$, Wilson's theorem gives $C^2 \equiv 1 \pmod p$, so
   $C \equiv c_0 \in \{1, -1\} \pmod p$ and $\left(\frac{C}{p}\right) = c_0$. Since $-1$ is a
   quadratic nonresidue modulo $p$, every column index $j \in \{1, \dots, m\}$ is uniquely congruent
   modulo $p$ to $s_k k^2$ with $k \in \{1, \dots, m\}$ and $s_k = \left(\frac{j}{p}\right) \in \{1, -1\}$.
   Reindexing columns transforms $M$ into $A_{i, k} = \left(\frac{i^2 - \delta_k k^2}{p}\right)$
   where $\delta_k = c_0 s_k \in \{1, -1\}$ satisfies $\prod_k \delta_k = c_0^m \left(\frac{m!}{p}\right)
   = c_0^2 = 1$. Writing $P_{i, k} = \left(\frac{i^2 - k^2}{p}\right)$ and
   $Q_{i, k} = \left(\frac{i^2 + k^2}{p}\right)$ over $\mathbb{Z}$, we establish:
   - $P^T = -P$, $Q^T = Q$, and $P Q = Q P$ (via the involutive inversion $x_l = x_i x_j x_k^{-1}$
     on the subgroup of nonzero squares in $\mathbb{F}_p^\times$);
   - $(P - Q) \equiv I_m \pmod 2$, so $\det(P - Q)$ is odd and hence nonzero in $\mathbb{Z}$;
   - $2 A = (P + Q) + (P - Q) D$ with $D = \mathrm{diag}(\delta)$, yielding the exact integer
     matrix identity $(P - Q) D (2 A)^T = -(2 A)(P - Q)$.
   Taking determinants with $m$ odd and $\det D = 1$ forces $\det(2 A) = -\det(2 A)$, hence
   $\det M = 0$.

2. **Case $p \equiv 1 \pmod 4$ (`det_legendreMatrix_ne_zero_of_mod_four_eq_one`):**
   Here $p \ge 5$ and $m = (p-1)/2 \ge 2$ is even. Reducing $M$ modulo $p$ via Euler's criterion
   gives $M_{i, j} \equiv (x_i + z_j)^m \pmod p$ with $x_i = i^2$ and $z_j = -C j$ in $\mathbb{F}_p$.
   Since $x_i^m = i^{p-1} = 1$ in $\mathbb{F}_p$, expanding $(x_i + z_j)^m$ collapses the $k = m$
   term into $k = 0$ and factors $(M \bmod p) = V B$ into two $m \times m$ matrices over
   $\mathbb{F}_p$. Polynomial root-counting over $\mathbb{F}_p[X]$ together with Wilson's relation
   $C^2 \equiv -1 \pmod p$ shows $\det V \ne 0$ and $\det B \ne 0$ in $\mathbb{F}_p$, so
   $\det M \not\equiv 0 \pmod p$ and in particular $\det M \ne 0$ in $\mathbb{Z}$.
-/

namespace OeisA226163Proofs

open Matrix Polynomial
open scoped BigOperators

/-! ### Helper Definitions Matching `OeisA226163.legendreMatrix` -/

/-- Exact copy of `OeisA226163.legendreMatrix` for standalone supporting theorem statements;
definitionally equal (`rfl`) to `OeisA226163.legendreMatrix`. -/
@[expose] public def legendreMatrixAux (p : ℕ) : Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℤ :=
  let m : ℕ := (p - 1) / 2
  let C : ℤ := m.factorial
  fun i j =>
    let i' : ℤ := i.val + 1
    let j' : ℤ := j.val + 1
    jacobiSym (i' * i' - C * j') p

/-! ### Section 1: Basic Modular and Polynomial Root Lemmas over `ZMod p` -/

lemma fin_succ_cast_ne_zero {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have hle : p ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) h
  omega

lemma fin_succ_intCast_ne_zero {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    ((i.val + 1 : ℤ) : ZMod p) ≠ 0 := by
  simpa [Nat.cast_add, Nat.cast_one] using fin_succ_cast_ne_zero (p := p) i

lemma prod_range_add_one_eq_factorial (m : ℕ) :
    (∏ t ∈ Finset.range m, (t + 1)) = m.factorial := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    ring

lemma poly_eval_finset_sum {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (a : R) :
    (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => simp [Finset.sum_insert hx, ih]

lemma poly_coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Polynomial.coeff_zero]
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Polynomial.coeff_add, ih]

lemma sq_inj_on_fin_half {p : ℕ} [Fact p.Prime] :
    Function.Injective (fun i : Fin ((p - 1) / 2) => (((i.val + 1 : ℕ) : ZMod p)) ^ 2) := by
  intro i j hij
  dsimp at hij
  have hsub :
      (((i.val + 1 : ℕ) : ZMod p) - ((j.val + 1 : ℕ) : ZMod p)) *
        (((i.val + 1 : ℕ) : ZMod p) + ((j.val + 1 : ℕ) : ZMod p)) = 0 := by
    linear_combination hij
  have hsum_ne : (((i.val + 1 : ℕ) : ZMod p) + ((j.val + 1 : ℕ) : ZMod p)) ≠ 0 := by
    have hcast :
        (((i.val + 1 : ℕ) : ZMod p) + ((j.val + 1 : ℕ) : ZMod p)) =
          (((i.val + 1) + (j.val + 1) : ℕ) : ZMod p) := by
      push_cast
      ring
    rw [hcast]
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hle : p ≤ (i.val + 1) + (j.val + 1) := Nat.le_of_dvd (by omega) h0
    omega
  have hdiff := (mul_eq_zero.mp hsub).resolve_right hsum_ne
  have heq_cast : ((i.val + 1 : ℕ) : ZMod p) = ((j.val + 1 : ℕ) : ZMod p) :=
    sub_eq_zero.mp hdiff
  have hp_gt1 : i.val + 1 < p := by omega
  have hp_gt2 : j.val + 1 < p := by omega
  have hval : (i.val + 1) % p = (j.val + 1) % p :=
    (ZMod.natCast_eq_natCast_iff (i.val + 1) (j.val + 1) p).mp heq_cast
  rw [Nat.mod_eq_of_lt hp_gt1, Nat.mod_eq_of_lt hp_gt2] at hval
  exact Fin.ext (by omega)

lemma half_factorial_ne_zero {p : ℕ} (hp : p.Prime) :
    (((p - 1) / 2).factorial : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← prod_range_add_one_eq_factorial ((p - 1) / 2), Nat.cast_prod]
  refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
  rw [Finset.mem_range] at hk
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  have hle : p ≤ k + 1 := Nat.le_of_dvd (by omega) h0
  have hp2 := hp.two_le
  omega

lemma choose_half_ne_zero {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≤ (p - 1) / 2) :
    (((p - 1) / 2).choose k : ZMod p) ≠ 0 := by
  have hfac := Nat.choose_mul_factorial_mul_factorial hk
  have hne := half_factorial_ne_zero hp
  rw [← hfac] at hne
  push_cast at hne
  intro h0
  apply hne
  simp [h0]

/-- Any polynomial over a field whose coefficients vanish at all degrees `≥ m` and that vanishes
on `m` distinct points is identically zero. -/
lemma poly_eq_zero_of_eval_zero_on_inj {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    (P : F[X]) (hdeg : ∀ d : ℕ, m ≤ d → P.coeff d = 0)
    (pts : Fin m → F) (hinj : Function.Injective pts)
    (heval : ∀ i : Fin m, P.eval (pts i) = 0) : P = 0 := by
  by_contra hP
  classical
  have hdeg_le : P.natDegree ≤ m - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    exact hdeg n (by omega)
  let S : Finset F := Finset.univ.image pts
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hS_sub : S.val ≤ P.roots :=
    (Multiset.le_iff_subset S.nodup).mpr fun a ha => by
      have haS : a ∈ S := ha
      rcases Finset.mem_image.mp haS with ⟨i, _, rfl⟩
      exact (Polynomial.mem_roots hP).mpr (heval i)
  have hcard_le : S.card ≤ P.roots.card := Multiset.card_le_card hS_sub
  have hroots_le : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-! ### Section 2: Case $p \equiv 3 \pmod 4 \implies \det(\text{legendreMatrix } p) = 0$ -/

lemma legendreSym_eq_of_intCast_eq {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) : legendreSym p a = legendreSym p b := by
  simp only [legendreSym, h]

lemma legendreSym_neg_one_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hmod : p % 4 = 3) :
    legendreSym p (-1) = -1 := by
  rw [legendreSym.eq_neg_one_iff]
  rw [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]
  omega

lemma legendreSym_neg_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hmod : p % 4 = 3) (a : ℤ) :
    legendreSym p (-a) = -legendreSym p a := by
  calc
    legendreSym p (-a) = legendreSym p ((-1) * a) := by ring_nf
    _ = legendreSym p (-1) * legendreSym p a := legendreSym.mul p (-1) a
    _ = -legendreSym p a := by rw [legendreSym_neg_one_of_mod_four_eq_three hmod]; ring

/-- Fold a nonzero element `w ≠ 0` of `ZMod p` (for odd `p ≥ 3`) into its unique representative
`l : Fin ((p-1)/2)` satisfying `((l.val + 1 : ZMod p)) = w` or `-w`, so
`((l.val + 1 : ZMod p))^2 = w^2`. -/
def foldNonzeroToFin {p : ℕ} [NeZero p] (w : ZMod p) (hw : w ≠ 0) (hp3 : 3 ≤ p)
    (hp_odd : p % 2 = 1) : Fin ((p - 1) / 2) :=
  if h : w.val ≤ (p - 1) / 2 then
    ⟨w.val - 1, by
      have hw_pos : 0 < w.val := Nat.pos_of_ne_zero fun h0 => hw ((ZMod.val_eq_zero w).mp h0)
      omega⟩
  else
    ⟨p - w.val - 1, by
      have hw_lt : w.val < p := w.val_lt
      omega⟩

def foldSign {p : ℕ} (w : ZMod p) : ℤ :=
  if w.val ≤ (p - 1) / 2 then 1 else -1

lemma foldSign_sq {p : ℕ} (w : ZMod p) : (foldSign w) ^ 2 = 1 := by
  unfold foldSign
  split_ifs <;> norm_num

lemma foldNonzeroToFin_cast_eq {p : ℕ} [NeZero p] (w : ZMod p) (hw : w ≠ 0) (hp3 : 3 ≤ p)
    (hp_odd : p % 2 = 1) :
    (((foldNonzeroToFin w hw hp3 hp_odd).val + 1 : ℕ) : ZMod p) = (foldSign w : ZMod p) * w := by
  unfold foldNonzeroToFin foldSign
  have hw_pos : 0 < w.val := Nat.pos_of_ne_zero fun h0 => hw ((ZMod.val_eq_zero w).mp h0)
  have hw_lt : w.val < p := w.val_lt
  split_ifs with h
  · dsimp
    have h1 : w.val - 1 + 1 = w.val := by omega
    rw [h1, ZMod.natCast_zmod_val, Int.cast_one, one_mul]
  · dsimp
    have h1 : p - w.val - 1 + 1 = p - w.val := by omega
    rw [h1, Nat.cast_sub (le_of_lt hw_lt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    simp

lemma foldNonzeroToFin_sq_eq {p : ℕ} [NeZero p] (w : ZMod p) (hw : w ≠ 0) (hp3 : 3 ≤ p)
    (hp_odd : p % 2 = 1) :
    ((((foldNonzeroToFin w hw hp3 hp_odd).val + 1 : ℕ) : ZMod p)) ^ 2 = w ^ 2 := by
  rw [foldNonzeroToFin_cast_eq w hw hp3 hp_odd, mul_pow]
  have hs : ((foldSign w : ZMod p)) ^ 2 = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod p) (foldSign_sq w)
    simpa using this
  rw [hs, one_mul]

/-- When $p \equiv 3 \pmod 4$, `legendreMatrix p` has determinant $0$. -/
public theorem det_legendreMatrix_eq_zero_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 3) : (legendreMatrixAux p).det = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  have hp_mod2 : p % 2 = 1 := by omega
  set m : ℕ := (p - 1) / 2
  have hm_odd : Odd m := by
    refine ⟨p / 4, ?_⟩
    omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h_not_sq_neg_one : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  -- 1. Column bijection τ : Fin m ≃ Fin m mapping k to the folded representative of (k+1)^2 mod p
  let u : Fin m → ZMod p := fun k => (((k.val + 1 : ℕ) : ZMod p)) ^ 2
  have hu_ne : ∀ k : Fin m, u k ≠ 0 := fun k => pow_ne_zero 2 (fin_succ_cast_ne_zero k)
  let τ_fun : Fin m → Fin m := fun k => foldNonzeroToFin (u k) (hu_ne k) hp3 hp_mod2
  let s : Fin m → ℤ := fun k => foldSign (u k)
  have hτ_cast : ∀ k : Fin m, (((τ_fun k).val + 1 : ℕ) : ZMod p) = (s k : ZMod p) * u k :=
    fun k => foldNonzeroToFin_cast_eq (u k) (hu_ne k) hp3 hp_mod2
  have hτ_inj : Function.Injective τ_fun := by
    intro k₁ k₂ hEq
    have hc : (s k₁ : ZMod p) * u k₁ = (s k₂ : ZMod p) * u k₂ := by
      rw [← hτ_cast k₁, ← hτ_cast k₂, hEq]
    have hs₁ : s k₁ = 1 ∨ s k₁ = -1 := by
      dsimp [s, foldSign]; split_ifs <;> simp
    have hs₂ : s k₂ = 1 ∨ s k₂ = -1 := by
      dsimp [s, foldSign]; split_ifs <;> simp
    rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2
    · rw [h1, h2] at hc
      simp only [Int.cast_one, one_mul] at hc
      exact sq_inj_on_fin_half (p := p) hc
    · exfalso
      rw [h1, h2] at hc
      simp only [Int.cast_one, one_mul, Int.cast_neg, neg_one_mul] at hc
      let y : ZMod p := (((k₁.val + 1 : ℕ) : ZMod p)) * (((k₂.val + 1 : ℕ) : ZMod p))⁻¹
      have hy : y * y = -1 := by
        have hk₂ : (((k₂.val + 1 : ℕ) : ZMod p)) ≠ 0 := fin_succ_cast_ne_zero k₂
        dsimp [y]
        field_simp [hk₂]
        dsimp [u] at hc
        linear_combination hc
      exact h_not_sq_neg_one ⟨y, hy.symm⟩
    · exfalso
      rw [h1, h2] at hc
      simp only [Int.cast_one, one_mul, Int.cast_neg, neg_one_mul] at hc
      let y : ZMod p := (((k₁.val + 1 : ℕ) : ZMod p)) * (((k₂.val + 1 : ℕ) : ZMod p))⁻¹
      have hy : y * y = -1 := by
        have hk₂ : (((k₂.val + 1 : ℕ) : ZMod p)) ≠ 0 := fin_succ_cast_ne_zero k₂
        dsimp [y]
        field_simp [hk₂]
        dsimp [u] at hc
        linear_combination -hc
      exact h_not_sq_neg_one ⟨y, hy.symm⟩
    · rw [h1, h2] at hc
      simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_inj] at hc
      exact sq_inj_on_fin_half (p := p) hc
  let τ : Equiv.Perm (Fin m) := Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
  have hτ_apply : ∀ k : Fin m, τ k = τ_fun k := fun _ => rfl
  have hs_leg : ∀ k : Fin m, legendreSym p (((τ k).val + 1 : ℤ)) = s k := by
    intro k
    have hcast_int :
        ((((τ k).val + 1 : ℤ)) : ZMod p) = ((s k * ((k.val + 1 : ℤ) ^ 2) : ℤ) : ZMod p) := by
      have := hτ_cast k
      dsimp [u] at this
      push_cast
      simpa [hτ_apply] using this
    rw [legendreSym_eq_of_intCast_eq hcast_int, legendreSym.mul,
      legendreSym.sq_one' p (fin_succ_intCast_ne_zero k), mul_one]
    have hsk : s k = 1 ∨ s k = -1 := by
      dsimp [s, foldSign]; split_ifs <;> simp
    rcases hsk with hk1 | hk1
    · rw [hk1, legendreSym.at_one]
    · rw [hk1, legendreSym_neg_one_of_mod_four_eq_three hmod]
  -- 2. Wilson's theorem gives (m!)^2 ≡ 1 (mod p), so m! ≡ c₀ ∈ {1, -1} (mod p)
  have hwilson_sq : ((m.factorial : ZMod p)) ^ 2 = 1 := by
    have hw := ZMod.wilsons_lemma p
    have hfac := ZMod.factorial_eq_neg_one_pow_mul_half_factorial_sq (p := p) hp_odd
    change ((p - 1).factorial : ZMod p) = (-1) ^ m * (m.factorial : ZMod p) ^ 2 at hfac
    rw [hfac, hm_odd.neg_one_pow, neg_one_mul, neg_inj] at hw
    exact hw
  have hfac_pm : (m.factorial : ZMod p) = 1 ∨ (m.factorial : ZMod p) = -1 :=
    sq_eq_one_iff.mp hwilson_sq
  let c₀ : ℤ := if (m.factorial : ZMod p) = 1 then 1 else -1
  have hc₀_pm : c₀ = 1 ∨ c₀ = -1 := by
    dsimp [c₀]; split_ifs <;> simp
  have hc₀_cast : ((m.factorial : ℤ) : ZMod p) = (c₀ : ZMod p) := by
    dsimp [c₀]
    split_ifs with h1
    · simpa using h1
    · rcases hfac_pm with hpos | hneg
      · exact absurd hpos h1
      · simpa using hneg
  have hc₀_leg : legendreSym p (m.factorial : ℤ) = c₀ := by
    rw [legendreSym_eq_of_intCast_eq hc₀_cast]
    rcases hc₀_pm with h1 | h1
    · rw [h1, legendreSym.at_one]
    · rw [h1, legendreSym_neg_one_of_mod_four_eq_three hmod]
  -- 3. Sign vector δ k = c₀ * s k has δ k ∈ {1, -1} and ∏ k, δ k = 1
  let δ : Fin m → ℤ := fun k => c₀ * s k
  have hδ_pm : ∀ k : Fin m, δ k = 1 ∨ δ k = -1 := by
    intro k
    have hsk : s k = 1 ∨ s k = -1 := by
      dsimp [s, foldSign]; split_ifs <;> simp
    dsimp [δ]
    rcases hc₀_pm with h1 | h1 <;> rcases hsk with h2 | h2 <;> simp [h1, h2]
  have hprod_leg_fac :
      (∏ j : Fin m, legendreSym p ((j.val + 1 : ℤ))) = legendreSym p (m.factorial : ℤ) := by
    have hprod_int : (∏ j : Fin m, ((j.val + 1 : ℤ))) = (m.factorial : ℤ) := by
      have hnat : (∏ j : Fin m, (j.val + 1)) = m.factorial := by
        rw [Fin.prod_univ_eq_prod_range (fun t => t + 1) m]
        exact prod_range_add_one_eq_factorial m
      exact_mod_cast hnat
    rw [← hprod_int]
    let f : ℤ →* ℤ :=
      { toFun := legendreSym p
        map_one' := legendreSym.at_one p
        map_mul' := legendreSym.mul p }
    exact (map_prod f (fun j : Fin m => (j.val + 1 : ℤ)) Finset.univ).symm
  have hδ_prod : (∏ k : Fin m, δ k) = 1 := by
    dsimp [δ]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hc₀_pow : c₀ ^ m = c₀ := by
      rcases hc₀_pm with h1 | h1
      · rw [h1, one_pow]
      · rw [h1, hm_odd.neg_one_pow]
    have hs_prod : (∏ k : Fin m, s k) = c₀ := by
      have : (∏ k : Fin m, s k) = ∏ k : Fin m, legendreSym p (((τ k).val + 1 : ℤ)) := by
        refine Finset.prod_congr rfl fun k _ => (hs_leg k).symm
      rw [this, Equiv.prod_comp τ (fun j : Fin m => legendreSym p ((j.val + 1 : ℤ))),
        hprod_leg_fac, hc₀_leg]
    rw [hc₀_pow, hs_prod]
    rcases hc₀_pm with h1 | h1 <;> simp [h1]
  -- 4. Reindex columns of legendreMatrixAux p by τ to obtain A
  let A : Matrix (Fin m) (Fin m) ℤ := fun i k =>
    legendreSym p (((i.val + 1 : ℤ) ^ 2) - δ k * ((k.val + 1 : ℤ) ^ 2))
  have hM_sub : (legendreMatrixAux p).submatrix id τ = A := by
    ext i k
    dsimp [legendreMatrixAux, Matrix.submatrix, A, m]
    rw [← jacobiSym.legendreSym.to_jacobiSym p]
    refine legendreSym_eq_of_intCast_eq ?_
    have hτk := hτ_cast k
    dsimp [u] at hτk
    have hc₀_nat : (((p - 1) / 2).factorial : ZMod p) = (c₀ : ZMod p) := by
      simpa [m] using hc₀_cast
    push_cast
    rw [hc₀_nat]
    have hτk' : (((τ k).val : ZMod p) + 1) = (s k : ZMod p) * ((k.val : ZMod p) + 1) ^ 2 := by
      simpa [hτ_apply, Nat.cast_add, Nat.cast_one] using hτk
    rw [hτk']
    dsimp [δ]
    push_cast
    ring
  -- 5. Matrices P and Q over ℤ
  let P : Matrix (Fin m) (Fin m) ℤ := fun i k =>
    legendreSym p (((i.val + 1 : ℤ) ^ 2) - ((k.val + 1 : ℤ) ^ 2))
  let Q : Matrix (Fin m) (Fin m) ℤ := fun i k =>
    legendreSym p (((i.val + 1 : ℤ) ^ 2) + ((k.val + 1 : ℤ) ^ 2))
  have hPT : Pᵀ = -P := by
    ext i k
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    dsimp [P]
    have hneg :
        ((k.val + 1 : ℤ) ^ 2 - (i.val + 1 : ℤ) ^ 2) =
          -(((i.val + 1 : ℤ) ^ 2 - (k.val + 1 : ℤ) ^ 2)) := by ring
    rw [hneg, legendreSym_neg_of_mod_four_eq_three hmod]
  have hQT : Qᵀ = Q := by
    ext i k
    dsimp [Matrix.transpose, Q]
    ring_nf
  -- 6. Commutativity P * Q = Q * P via the involutive inversion on squares in (ZMod p)ˣ
  have hPQ : P * Q = Q * P := by
    ext i j
    dsimp [Matrix.mul_apply]
    let w : Fin m → ZMod p := fun k =>
      (((i.val + 1 : ℕ) : ZMod p)) * (((j.val + 1 : ℕ) : ZMod p)) *
        (((k.val + 1 : ℕ) : ZMod p))⁻¹
    have hw_ne : ∀ k : Fin m, w k ≠ 0 := by
      intro k
      exact mul_ne_zero
        (mul_ne_zero (fin_succ_cast_ne_zero i) (fin_succ_cast_ne_zero j))
        (inv_ne_zero (fin_succ_cast_ne_zero k))
    let φ_fun : Fin m → Fin m := fun k => foldNonzeroToFin (w k) (hw_ne k) hp3 hp_mod2
    have hφ_sq : ∀ k : Fin m, u (φ_fun k) = u i * u j * (u k)⁻¹ := by
      intro k
      dsimp [u, φ_fun]
      rw [foldNonzeroToFin_sq_eq (w k) (hw_ne k) hp3 hp_mod2]
      dsimp [w]
      ring
    have hφ_invol : Function.Involutive φ_fun := by
      intro k
      apply sq_inj_on_fin_half (p := p)
      change u (φ_fun (φ_fun k)) = u k
      rw [hφ_sq (φ_fun k), hφ_sq k]
      have hui : u i ≠ 0 := hu_ne i
      have huj : u j ≠ 0 := hu_ne j
      have huk : u k ≠ 0 := hu_ne k
      field_simp [hui, huj, huk]
    let φ : Equiv.Perm (Fin m) := hφ_invol.toPerm
    rw [← Equiv.sum_comp φ (fun l : Fin m => P i l * Q l j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    change P i (φ_fun k) * Q (φ_fun k) j = Q i k * P k j
    dsimp [P, Q]
    rw [← legendreSym.mul, ← legendreSym.mul]
    set a_int : ℤ :=
      (((i.val + 1 : ℤ) ^ 2) - (((φ_fun k).val + 1 : ℤ) ^ 2)) *
        ((((φ_fun k).val + 1 : ℤ) ^ 2) + ((j.val + 1 : ℤ) ^ 2))
    set b_int : ℤ :=
      (((i.val + 1 : ℤ) ^ 2) + ((k.val + 1 : ℤ) ^ 2)) *
        (((k.val + 1 : ℤ) ^ 2) - ((j.val + 1 : ℤ) ^ 2))
    -- Lift r ≠ 0 in ZMod p with (a_int : ZMod p) = r^2 * (b_int : ZMod p)
    let r : ZMod p :=
      (((i.val + 1 : ℕ) : ZMod p)) * (((j.val + 1 : ℕ) : ZMod p)) *
        ((((k.val + 1 : ℕ) : ZMod p)) ^ 2)⁻¹
    have hr_ne : r ≠ 0 := by
      exact mul_ne_zero
        (mul_ne_zero (fin_succ_cast_ne_zero i) (fin_succ_cast_ne_zero j))
        (inv_ne_zero (hu_ne k))
    have h_ab_mod : (a_int : ZMod p) = r ^ 2 * (b_int : ZMod p) := by
      have hφk := hφ_sq k
      have hk_ne : (((k.val + 1 : ℕ) : ZMod p)) ≠ 0 := fin_succ_cast_ne_zero k
      have ha_cast : (a_int : ZMod p) = (u i - u (φ_fun k)) * (u (φ_fun k) + u j) := by
        dsimp [a_int, u]; push_cast; ring
      have hb_cast : (b_int : ZMod p) = (u i + u k) * (u k - u j) := by
        dsimp [b_int, u]; push_cast; ring
      rw [ha_cast, hb_cast, hφk]
      dsimp [r, u]
      field_simp [hk_ne]
    have hr_val_ne : ((r.val : ℤ) : ZMod p) ≠ 0 := by
      simpa [ZMod.natCast_zmod_val] using hr_ne
    have h_ab_int :
        (a_int : ZMod p) = ((((r.val : ℤ) ^ 2) * b_int : ℤ) : ZMod p) := by
      push_cast
      simpa [ZMod.natCast_zmod_val] using h_ab_mod
    rw [legendreSym_eq_of_intCast_eq h_ab_int, legendreSym.mul,
      legendreSym.sq_one' p hr_val_ne, one_mul]
  -- 7. Parity of (P - Q) proves (P - Q).det ≠ 0
  have hPQ_det_ne : (P - Q).det ≠ 0 := by
    intro hdet0
    have hmap : ((Int.castRingHom (ZMod 2)).mapMatrix (P - Q)) = 1 := by
      ext i k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, eq_intCast,
        Matrix.one_apply]
      split_ifs with hik
      · subst hik
        have hP0 : P i i = 0 := by
          dsimp [P]; rw [sub_self, legendreSym.at_zero]
        have hQ_ne : ((((i.val + 1 : ℤ) ^ 2) + ((i.val + 1 : ℤ) ^ 2) : ℤ) : ZMod p) ≠ 0 := by
          have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := by
            intro h20
            rw [ZMod.natCast_eq_zero_iff] at h20
            have := Nat.le_of_dvd (by decide) h20
            omega
          have hsq : (((i.val + 1 : ℕ) : ZMod p)) ^ 2 ≠ 0 := hu_ne i
          have : ((((i.val + 1 : ℤ) ^ 2) + ((i.val + 1 : ℤ) ^ 2) : ℤ) : ZMod p) =
              ((2 : ℕ) : ZMod p) * (((i.val + 1 : ℕ) : ZMod p)) ^ 2 := by
            push_cast; ring
          rw [this]
          exact mul_ne_zero h2 hsq
        have hQ_pm : Q i i = 1 ∨ Q i i = -1 := legendreSym.eq_one_or_neg_one p hQ_ne
        rw [hP0]
        rcases hQ_pm with h1 | h1 <;> rw [h1] <;> decide
      · have hdiff_ne : ((((i.val + 1 : ℤ) ^ 2) - ((k.val + 1 : ℤ) ^ 2) : ℤ) : ZMod p) ≠ 0 := by
          intro h0
          have : u i = u k := by
            apply sub_eq_zero.mp
            dsimp [u]
            simpa [Nat.cast_add, Nat.cast_one] using h0
          exact hik (sq_inj_on_fin_half (p := p) this)
        have hsum_ne : ((((i.val + 1 : ℤ) ^ 2) + ((k.val + 1 : ℤ) ^ 2) : ℤ) : ZMod p) ≠ 0 := by
          intro h0
          have hui_neg : u i = -u k := by
            apply eq_neg_of_add_eq_zero_left
            dsimp [u]
            simpa [Nat.cast_add, Nat.cast_one] using h0
          let y : ZMod p := (((i.val + 1 : ℕ) : ZMod p)) * (((k.val + 1 : ℕ) : ZMod p))⁻¹
          have hy : y * y = -1 := by
            have hk_ne : (((k.val + 1 : ℕ) : ZMod p)) ≠ 0 := fin_succ_cast_ne_zero k
            dsimp [y]
            field_simp [hk_ne]
            dsimp [u] at hui_neg
            linear_combination hui_neg
          exact h_not_sq_neg_one ⟨y, hy.symm⟩
        have hP_pm : P i k = 1 ∨ P i k = -1 := legendreSym.eq_one_or_neg_one p hdiff_ne
        have hQ_pm : Q i k = 1 ∨ Q i k = -1 := legendreSym.eq_one_or_neg_one p hsum_ne
        rcases hP_pm with h1 | h1 <;> rcases hQ_pm with h2 | h2 <;> rw [h1, h2] <;> decide
    have hdet1 : ((Int.castRingHom (ZMod 2)) (P - Q).det) = 1 := by
      rw [RingHom.map_det, hmap, Matrix.det_one]
    rw [hdet0, map_zero] at hdet1
    exact zero_ne_one hdet1
  -- 8. Exact integer identity 2 • A = (P + Q) + (P - Q) * D and determinant kill-shot
  let D : Matrix (Fin m) (Fin m) ℤ := Matrix.diagonal δ
  let B2 : Matrix (Fin m) (Fin m) ℤ := (2 : ℤ) • A
  have hB2_eq : B2 = (P + Q) + (P - Q) * D := by
    ext i k
    simp only [B2, D, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_diagonal]
    rcases hδ_pm k with h1 | h1
    · have hAik : A i k = P i k := by dsimp [A, P]; rw [h1, one_mul]
      rw [hAik, h1]; ring
    · have hAik : A i k = Q i k := by
        dsimp [A, Q]; rw [h1]; ring_nf
      rw [hAik, h1]; ring
  have hDD : D * D = 1 := by
    ext i k
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hik
    · rcases hδ_pm i with h1 | h1 <;> simp [h1]
    · rfl
  have hDT : Dᵀ = D := Matrix.diagonal_transpose δ
  have hP_add_QT : (P + Q)ᵀ = -(P - Q) := by
    rw [Matrix.transpose_add, hPT, hQT]
    ext i k
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
    ring
  have hP_sub_QT : (P - Q)ᵀ = -(P + Q) := by
    rw [Matrix.transpose_sub, hPT, hQT]
    ext i k
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
    ring
  have hB2T : B2ᵀ = -(P - Q) - D * (P + Q) := by
    rw [hB2_eq, Matrix.transpose_add, Matrix.transpose_mul, hDT, hP_add_QT, hP_sub_QT,
      Matrix.mul_neg]
    abel
  have hcomm_PQ : (P - Q) * (P + Q) = (P + Q) * (P - Q) := by
    simp only [mul_add, sub_mul, add_mul, mul_sub, hPQ]
    abel
  have hkill : (P - Q) * D * B2ᵀ = -(B2 * (P - Q)) := by
    rw [hB2T, hB2_eq]
    calc
      (P - Q) * D * (-(P - Q) - D * (P + Q))
          = -((P - Q) * D * (P - Q)) - (P - Q) * (D * D) * (P + Q) := by
            noncomm_ring
      _ = -((P - Q) * D * (P - Q)) - (P - Q) * (P + Q) := by
            rw [hDD, Matrix.mul_one]
      _ = -((P - Q) * D * (P - Q)) - (P + Q) * (P - Q) := by
            rw [hcomm_PQ]
      _ = -(((P + Q) + (P - Q) * D) * (P - Q)) := by
            noncomm_ring
  have hdet_D : D.det = 1 := by
    rw [Matrix.det_diagonal, hδ_prod]
  have hdet_kill := congrArg Matrix.det hkill
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_D, mul_one,
    Matrix.det_neg, Fintype.card_fin, hm_odd.neg_one_pow, Matrix.det_mul] at hdet_kill
  have hB2_det_zero : B2.det = 0 := by
    have : (P - Q).det * (2 * B2.det) = 0 := by linarith
    have h2 : 2 * B2.det = 0 := (mul_eq_zero.mp this).resolve_left hPQ_det_ne
    omega
  have hA_det_zero : A.det = 0 := by
    dsimp [B2] at hB2_det_zero
    rw [Matrix.det_smul, Fintype.card_fin] at hB2_det_zero
    have h2pow : (2 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by decide)
    exact (mul_eq_zero.mp hB2_det_zero).resolve_left h2pow
  have hsub_T : ((legendreMatrixAux p)ᵀ).submatrix τ id = Aᵀ := by
    rw [← hM_sub]
    rfl
  have hsub_det : ((legendreMatrixAux p)ᵀ.submatrix τ id).det = Aᵀ.det :=
    congrArg Matrix.det hsub_T
  rw [Matrix.det_permute, Matrix.det_transpose, Matrix.det_transpose, hA_det_zero] at hsub_det
  have hsign_ne : (Equiv.Perm.sign τ : ℤ) ≠ 0 := Units.ne_zero (Equiv.Perm.sign τ)
  exact (mul_eq_zero.mp hsub_det).resolve_left hsign_ne

/-! ### Section 3: Case $p \equiv 1 \pmod 4 \implies \det(\text{legendreMatrix } p) \ne 0$ -/

/-- When $p \equiv 1 \pmod 4$ is prime, `legendreMatrix p` has nonzero determinant
(in fact $\det(\text{legendreMatrix } p) \not\equiv 0 \pmod p$). -/
public theorem det_legendreMatrix_ne_zero_of_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 1) : (legendreMatrixAux p).det ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  set m : ℕ := (p - 1) / 2
  have hm_ge2 : 2 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have h2m : 2 * m = p - 1 := by omega
  have hm_div : p / 2 = m := by omega
  let Mp : Matrix (Fin m) (Fin m) (ZMod p) :=
    (Int.castRingHom (ZMod p)).mapMatrix (legendreMatrixAux p)
  suffices hMp_det : Mp.det ≠ 0 by
    intro h0
    apply hMp_det
    dsimp [Mp]
    rw [← RingHom.map_det, h0, map_zero]
  let x : Fin m → ZMod p := fun i => (((i.val + 1 : ℕ) : ZMod p)) ^ 2
  let C_p : ZMod p := (m.factorial : ZMod p)
  have hCp_ne : C_p ≠ 0 := half_factorial_ne_zero hp
  let z : Fin m → ZMod p := fun j => -(C_p * ((j.val + 1 : ℕ) : ZMod p))
  have hx_inj : Function.Injective x := sq_inj_on_fin_half (p := p)
  have hz_inj : Function.Injective z := by
    intro j₁ j₂ hj
    dsimp [z] at hj
    have hmul : C_p * ((j₁.val + 1 : ℕ) : ZMod p) = C_p * ((j₂.val + 1 : ℕ) : ZMod p) :=
      neg_inj.mp hj
    have hcast : ((j₁.val : ZMod p) + 1) = ((j₂.val : ZMod p) + 1) := by
      simpa using mul_left_cancel₀ hCp_ne hmul
    have hcast0 : ((j₁.val : ℕ) : ZMod p) = ((j₂.val : ℕ) : ZMod p) := add_right_cancel hcast
    have h1 : j₁.val < p := by omega
    have h2 : j₂.val < p := by omega
    have hval : j₁.val % p = j₂.val % p := by
      simpa [ZMod.natCast_eq_natCast_iff, Nat.ModEq] using hcast0
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
    exact Fin.ext hval
  have hx_pow_m : ∀ i : Fin m, (x i) ^ m = 1 := by
    intro i
    dsimp [x]
    rw [← pow_mul, h2m]
    exact ZMod.pow_card_sub_one_eq_one (fin_succ_cast_ne_zero i)
  -- Factor Mp = V * B over ZMod p
  let V : Matrix (Fin m) (Fin m) (ZMod p) := fun i k => (x i) ^ k.val
  let B : Matrix (Fin m) (Fin m) (ZMod p) := fun k j =>
    if k.val = 0 then 1 + (z j) ^ m
    else (m.choose k.val : ZMod p) * (z j) ^ (m - k.val)
  have hMp_fac : Mp = V * B := by
    ext i j
    have hMp_ij : Mp i j = ((legendreMatrixAux p i j : ℤ) : ZMod p) := rfl
    rw [hMp_ij]
    dsimp [legendreMatrixAux]
    rw [← jacobiSym.legendreSym.to_jacobiSym p, legendreSym.eq_pow, hm_div]
    have hcast :
        ((((i.val + 1 : ℤ) * (i.val + 1 : ℤ) -
          (((p - 1) / 2).factorial : ℤ) * (j.val + 1 : ℤ)) : ℤ) :
          ZMod p) = x i + z j := by
      dsimp [x, z, C_p, m]
      push_cast
      ring
    rw [hcast, add_pow]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, hx_pow_m i]
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => (x i) ^ k * (z j) ^ (m - k) * (m.choose k : ZMod p)) m]
    rw [Matrix.mul_apply]
    dsimp [V, B]
    have h0_mem : (⟨0, hm_pos⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0_mem]
    symm
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have hhead :
        (x i) ^ (0 : ℕ) * (1 + (z j) ^ m) =
          ((x i) ^ (0 : ℕ) * (z j) ^ (m - 0) * (m.choose 0 : ZMod p)) + 1 := by
      simp [add_comm]
    have htail :
        ∑ k ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm_pos⟩,
            (x i) ^ k.val *
              (if k.val = 0 then 1 + (z j) ^ m
               else (m.choose k.val : ZMod p) * (z j) ^ (m - k.val)) =
          ∑ k ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm_pos⟩,
            (x i) ^ k.val * (z j) ^ (m - k.val) * (m.choose k.val : ZMod p) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k.val ≠ 0 := by
        intro hval0
        exact (Finset.mem_erase.mp hk).1 (Fin.ext hval0)
      split_ifs with h
      · exact absurd h hk0
      · ring
    have h0_if :
        (if (⟨0, hm_pos⟩ : Fin m).val = 0 then 1 + (z j) ^ m
         else (m.choose (⟨0, hm_pos⟩ : Fin m).val : ZMod p) *
           (z j) ^ (m - (⟨0, hm_pos⟩ : Fin m).val)) = 1 + (z j) ^ m := rfl
    rw [h0_if, htail]
    dsimp at hhead ⊢
    linear_combination hhead
  -- Prove V.det ≠ 0 by polynomial root counting
  have hV_det : V.det ≠ 0 := by
    intro hV0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hV0 with ⟨c, hc_ne, hVc⟩
    let P : (ZMod p)[X] := ∑ k : Fin m, Polynomial.C (c k) * Polynomial.X ^ k.val
    have hP_deg : ∀ d : ℕ, m ≤ d → P.coeff d = 0 := by
      intro d hd
      dsimp [P]
      rw [poly_coeff_finset_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h
      · omega
      · exact mul_zero _
    have hP_eval : ∀ i : Fin m, P.eval (x i) = 0 := by
      intro i
      have hi := congrFun hVc i
      dsimp [Matrix.mulVec, dotProduct, V] at hi
      dsimp [P]
      rw [poly_eval_finset_sum]
      have hsum_eq :
          (∑ k : Fin m, (Polynomial.C (c k) * Polynomial.X ^ k.val).eval (x i)) =
            ∑ k : Fin m, (x i) ^ k.val * c k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_comm]
      rw [hsum_eq]
      exact hi
    have hP0 : P = 0 := poly_eq_zero_of_eval_zero_on_inj hm_pos P hP_deg x hx_inj hP_eval
    apply hc_ne
    funext k
    change c k = 0
    have hk_coeff : P.coeff k.val = 0 := by rw [hP0, Polynomial.coeff_zero]
    change (∑ l : Fin m, Polynomial.C (c l) * Polynomial.X ^ l.val).coeff k.val = 0 at hk_coeff
    rw [poly_coeff_finset_sum] at hk_coeff
    have hsingle : (∑ l : Fin m, (Polynomial.C (c l) * Polynomial.X ^ l.val).coeff k.val) = c k := by
      rw [Finset.sum_eq_single k]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with h
        · exact mul_one _
        · exact absurd rfl h
      · intro l _ hlk
        have hval : k.val ≠ l.val := fun hv => hlk (Fin.ext hv).symm
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with h
        · exact absurd h hval
        · exact mul_zero _
      · intro hk_abs; exact absurd (Finset.mem_univ k) hk_abs
    rw [hsingle] at hk_coeff
    exact hk_coeff
  -- Prove B.det ≠ 0 by polynomial root counting + Wilson's theorem for p % 4 = 1
  have hB_det : B.det ≠ 0 := by
    intro hB0
    have hBT0 : Bᵀ.det = 0 := by rw [Matrix.det_transpose, hB0]
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hBT0 with ⟨c, hc_ne, hBTc⟩
    let k0 : Fin m := ⟨0, hm_pos⟩
    let Q : (ZMod p)[X] :=
      Polynomial.C (c k0) * (1 + Polynomial.X ^ m) +
        ∑ k ∈ Finset.univ.erase k0,
          Polynomial.C (c k * (m.choose k.val : ZMod p)) * Polynomial.X ^ (m - k.val)
    have hQ_eval : ∀ j : Fin m, Q.eval (z j) = 0 := by
      intro j
      have hj := congrFun hBTc j
      dsimp [Matrix.mulVec, dotProduct, Matrix.transpose, B] at hj
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)] at hj
      dsimp [Q]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, poly_eval_finset_sum]
      have htail :
          (∑ k ∈ Finset.univ.erase k0,
              (Polynomial.C (c k * (m.choose k.val : ZMod p)) *
                Polynomial.X ^ (m - k.val)).eval (z j)) =
            ∑ k ∈ Finset.univ.erase k0,
              (if k.val = 0 then 1 + (z j) ^ m
               else (m.choose k.val : ZMod p) * (z j) ^ (m - k.val)) * c k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0_ne : k.val ≠ 0 := fun hv => (Finset.mem_erase.mp hk).1 (Fin.ext hv)
        split_ifs with h
        · exact absurd h hk0_ne
        · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          ring
      rw [htail]
      have h0_if :
          (if k0.val = 0 then 1 + (z j) ^ m
           else (m.choose k0.val : ZMod p) * (z j) ^ (m - k0.val)) = 1 + (z j) ^ m := rfl
      rw [h0_if] at hj
      linear_combination hj
    have hQ_coeff_gt : ∀ d : ℕ, m < d → Q.coeff d = 0 := by
      intro d hd
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_one,
        Polynomial.coeff_X_pow]
      rw [poly_coeff_finset_sum]
      have hd0 : d ≠ 0 := by omega
      have hdm : d ≠ m := by omega
      have hsum0 :
          (∑ k ∈ Finset.univ.erase k0,
            (Polynomial.C (c k * (m.choose k.val : ZMod p)) *
              Polynomial.X ^ (m - k.val)).coeff d) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with h
        · omega
        · exact mul_zero _
      rw [hsum0]
      simp [hd0, hdm]
    have hQ_coeff_m : Q.coeff m = c k0 := by
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_one,
        Polynomial.coeff_X_pow]
      rw [poly_coeff_finset_sum]
      have hm0 : m ≠ 0 := by omega
      have hsum0 :
          (∑ k ∈ Finset.univ.erase k0,
            (Polynomial.C (c k * (m.choose k.val : ZMod p)) *
              Polynomial.X ^ (m - k.val)).coeff m) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk0_ne : k.val ≠ 0 := fun hv => (Finset.mem_erase.mp hk).1 (Fin.ext hv)
        have hk_lt : k.val < m := k.isLt
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with h
        · omega
        · exact mul_zero _
      rw [hsum0]
      simp [hm0]
    by_cases hc0 : c k0 = 0
    · have hQ_deg : ∀ d : ℕ, m ≤ d → Q.coeff d = 0 := by
        intro d hd
        rcases eq_or_lt_of_le hd with rfl | hlt
        · rw [hQ_coeff_m, hc0]
        · exact hQ_coeff_gt d hlt
      have hQ0 : Q = 0 := poly_eq_zero_of_eval_zero_on_inj hm_pos Q hQ_deg z hz_inj hQ_eval
      apply hc_ne
      funext k
      change c k = 0
      by_cases hk : k = k0
      · rw [hk, hc0]
      · have hk_lt : k.val < m := k.isLt
        have hcoeff := congrArg (fun q : (ZMod p)[X] => q.coeff (m - k.val)) hQ0
        simp only [Q, hc0, map_zero, zero_mul, zero_add, Polynomial.coeff_zero] at hcoeff
        rw [poly_coeff_finset_sum] at hcoeff
        have hsingle :
            (∑ l ∈ Finset.univ.erase k0,
              (Polynomial.C (c l * (m.choose l.val : ZMod p)) *
                Polynomial.X ^ (m - l.val)).coeff (m - k.val)) =
              c k * (m.choose k.val : ZMod p) := by
          rw [Finset.sum_eq_single k]
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            split_ifs with h
            · exact mul_one _
            · exact absurd rfl h
          · intro l _ hlk
            have hl_lt : l.val < m := l.isLt
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            split_ifs with h
            · exfalso
              apply hlk
              exact Fin.ext (by omega)
            · exact mul_zero _
          · intro hnot
            exact absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) hnot
        rw [hsingle] at hcoeff
        exact (mul_eq_zero.mp hcoeff).resolve_right (choose_half_ne_zero hp (le_of_lt hk_lt))
    · -- Case c k0 ≠ 0: compare (c k0)⁻¹ • Q against ∏ j, (X - C (z j))
      let W : (ZMod p)[X] := ∏ j : Fin m, (Polynomial.X - Polynomial.C (z j))
      have hW_monic : W.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ =>
        Polynomial.monic_X_sub_C (z j)
      have hW_deg : W.natDegree = m := by
        dsimp [W]
        rw [Polynomial.natDegree_prod_of_monic (Finset.univ : Finset (Fin m))
          (fun j => Polynomial.X - Polynomial.C (z j))
          (fun j _ => Polynomial.monic_X_sub_C (z j))]
        simp
      let R : (ZMod p)[X] := Polynomial.C ((c k0)⁻¹) * Q - W
      have hR_deg : ∀ d : ℕ, m ≤ d → R.coeff d = 0 := by
        intro d hd
        simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le hd with rfl | hlt
        · have hWm : W.coeff m = 1 := by
            rw [← hW_deg]; exact hW_monic.leadingCoeff
          rw [hQ_coeff_m, inv_mul_cancel₀ hc0, hWm, sub_self]
        · have hWgt : W.coeff d = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hQ_coeff_gt d hlt, mul_zero, hWgt, sub_self]
      have hR_eval : ∀ j : Fin m, R.eval (z j) = 0 := by
        intro j
        simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          hQ_eval j, mul_zero, zero_sub, neg_eq_zero]
        simp only [W, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (z j))
      have hR0 : R = 0 := poly_eq_zero_of_eval_zero_on_inj hm_pos R hR_deg z hz_inj hR_eval
      have hReval0 := congrArg (Polynomial.eval 0) hR0
      have hQ_eval0 : Q.eval 0 = c k0 := by
        dsimp [Q]
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, poly_eval_finset_sum]
        have hm0 : m ≠ 0 := by omega
        have hsum0 :
            (∑ k ∈ Finset.univ.erase k0,
              (Polynomial.C (c k * (m.choose k.val : ZMod p)) *
                Polynomial.X ^ (m - k.val)).eval 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hk_lt : k.val < m := k.isLt
          have hmk : m - k.val ≠ 0 := by omega
          simp [zero_pow hmk]
        rw [hsum0, zero_pow hm0]
        ring
      have hW_eval0 : W.eval 0 = C_p ^ m * C_p := by
        simp only [W, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, zero_sub]
        have hneg_z : ∀ j : Fin m, -z j = C_p * ((j.val + 1 : ℕ) : ZMod p) := by
          intro j; dsimp [z]; ring
        simp_rw [hneg_z]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hprod_fac : (∏ j : Fin m, ((j.val + 1 : ℕ) : ZMod p)) = C_p := by
          have hnat : (∏ j : Fin m, (j.val + 1)) = m.factorial := by
            rw [Fin.prod_univ_eq_prod_range (fun t => t + 1) m]
            exact prod_range_add_one_eq_factorial m
          dsimp [C_p]
          rw [← hnat]
          push_cast
          rfl
        rw [hprod_fac]
      simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_zero, hQ_eval0, inv_mul_cancel₀ hc0, hW_eval0] at hReval0
      have hCp_eq1 : C_p ^ m * C_p = 1 := (sub_eq_zero.mp hReval0).symm
      have hCp_sq_neg1 : C_p ^ 2 = -1 := by
        have := ZMod.half_factorial_sq_eq_neg_one (p := p) (by omega)
        simpa [C_p, hm_div] using this
      have hCp_2m : C_p ^ (2 * m) = 1 := by
        rw [h2m]
        exact ZMod.pow_card_sub_one_eq_one hCp_ne
      have h1_eq_neg1 : (1 : ZMod p) = -1 := by
        calc
          (1 : ZMod p) = (C_p ^ m * C_p) ^ 2 := by rw [hCp_eq1, one_pow]
          _ = C_p ^ (2 * m) * C_p ^ 2 := by ring
          _ = 1 * (-1) := by rw [hCp_2m, hCp_sq_neg1]
          _ = -1 := one_mul (-1)
      have h2_zero : ((2 : ℕ) : ZMod p) = 0 := by
        have h11 : ((1 + 1 : ℕ) : ZMod p) = 0 := by
          push_cast
          linear_combination h1_eq_neg1
        exact h11
      rw [ZMod.natCast_eq_zero_iff] at h2_zero
      have := Nat.le_of_dvd (by decide) h2_zero
      omega
  rw [hMp_fac, Matrix.det_mul]
  exact mul_ne_zero hV_det hB_det

/-! ### Section 4: Characterization for All Odd Primes and `Nat.nth Nat.Prime (n - 1)` -/

/-- Full prime characterization: for every prime $p \ge 3$,
$\det(\text{legendreMatrix } p) = 0 \iff p \equiv 3 \pmod 4$. -/
public theorem det_legendreMatrix_eq_zero_iff {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (legendreMatrixAux p).det = 0 ↔ p % 4 = 3 := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · exact iff_of_false (det_legendreMatrix_ne_zero_of_mod_four_eq_one hp h1) (by omega)
  · exact iff_of_true (det_legendreMatrix_eq_zero_of_mod_four_eq_three hp h3) h3

lemma nth_prime_zero_eq_two : Nat.nth Nat.Prime 0 = 2 := by
  rw [Nat.nth_zero]
  exact le_antisymm (Nat.sInf_le Nat.prime_two)
    (le_csInf ⟨2, Nat.prime_two⟩ fun p hp => hp.two_le)

/-- Discharges `OeisA226163.conjecture` unconditionally for all $n \ge 2$. -/
public theorem conjecture_proof (n : ℕ) (hn : 2 ≤ n) :
    (legendreMatrixAux (Nat.nth Nat.Prime (n - 1))).det = 0 ↔
      Nat.nth Nat.Prime (n - 1) % 4 = 3 := by
  set p : ℕ := Nat.nth Nat.Prime (n - 1)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hgt2 : 2 < p := by
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime (a := 0) (b := n - 1) (by omega)
    simpa [p, nth_prime_zero_eq_two] using hmono
  exact det_legendreMatrix_eq_zero_iff hp (by omega)

end OeisA226163Proofs
