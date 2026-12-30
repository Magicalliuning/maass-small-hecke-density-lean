/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Minorant & Majorant Moment Bounds for Small Hecke Eigenvalues

Formalization of the polynomial minorant/majorant moment method for natural densities of
prime-indexed Hecke eigenvalues `|λ_f(p)| < r` and `|λ_f(p)| ≤ r` of weight-zero
Hecke–Maass cusp forms for `SL₂(ℤ)` (following Kumari–Sali–Walji, `arXiv:2612.36483v1`),
covering:

1. General degree-≤4 polynomial minorant and majorant density transfer principles.
2. Unconditional degree-1 (Ramakrishnan) lower bound `1 - 1 / r²` for `r > 1`.
3. Unconditional degree-3 Kumari–Sali–Walji lower bound
   `(-r⁴ + 3 r² - 1) / (r² (5 - 2 r²))` for `(3 - √5) / 2 < r² < 2`
   (threshold `r₁ = (√5 - 1) / 2 ≈ 0.6180`, giving `≥ 1 / 3` at `r = 1`).
4. Sharp Ramanujan-improved degree-4 lower bound (Regime A, `(6 - √21) / 5 < r² < 3 / 2`)
   `(-5 r⁴ + 12 r² - 3) / (12 r² (2 - r²))`
   (lowering the positivity threshold to `r_Ram = √((6 - √21) / 5) ≈ 0.5324`,
   giving `≥ 35 / 369 ≈ 0.09485` at `r = 3 / 5`, and strictly improving the unconditional
   bound on the entire interval `(3 - √5) / 2 < r² < 1`).
5. Sharp Ramanujan-improved degree-4 lower bound (Regime B, `2 < r² < 4`)
   `1 - 3 / (r² (2 r⁴ - 6 r² + 6) (4 - r²)) - (r² - 1)(3 - r²) / (4 (5 r² - 6) (4 - r²))`
   (giving `≥ 5 / 6` at `r = √3`, strictly improving Ramakrishnan's `2 / 3`).
6. Unconditional upper bounds: zero-eigenvalue density `≤ 1 / 3`, and
   `≤ 3 / ((1 - r²)² (3 - r²)²)` for `0 ≤ r < 1`.
-/

noncomputable section
namespace MaassDensity
open Filter Topology

/-! ### Prime Counting Averages and Moment Hypothesis -/

/-- The finite set of prime numbers `p ≤ x`. -/
def primesUpTo (x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter Nat.Prime

/-- Arithmetic average of a real-valued function `g` over primes `p ≤ x`. -/
def primeAvg (g : ℕ → ℝ) (x : ℕ) : ℝ :=
  (∑ p ∈ primesUpTo x, g p) / ((primesUpTo x).card : ℝ)

/-- Natural density ratio of primes `p ≤ x` with `|λ(p)| < r`. -/
def smallEigenvalueRatio (lam : ℕ → ℝ) (r : ℝ) (x : ℕ) : ℝ :=
  (((primesUpTo x).filter fun p => |lam p| < r).card : ℝ) / ((primesUpTo x).card : ℝ)

/-- Natural density ratio of primes `p ≤ x` with `|λ(p)| ≤ r`. -/
def smallEigenvalueRatioLe (lam : ℕ → ℝ) (r : ℝ) (x : ℕ) : ℝ :=
  (((primesUpTo x).filter fun p => |lam p| ≤ r).card : ℝ) / ((primesUpTo x).card : ℝ)

/-- The unconditional first four even asymptotic moments (`M₂ = 1, M₄ = 2, M₆ = 5, M₈ = 14`,
the Catalan numbers `C₁, C₂, C₃, C₄`) of prime-indexed Hecke eigenvalues of a weight-zero
Hecke–Maass cusp form for `SL₂(ℤ)` (from Rankin–Selberg and Kim–Shahidi / Kim `Symᵐ`, `m ≤ 4`). -/
structure HasEvenMoments4 (lam : ℕ → ℝ) : Prop where
  m2 : Tendsto (primeAvg fun p => lam p ^ 2) atTop (nhds 1)
  m4 : Tendsto (primeAvg fun p => lam p ^ 4) atTop (nhds 2)
  m6 : Tendsto (primeAvg fun p => lam p ^ 6) atTop (nhds 5)
  m8 : Tendsto (primeAvg fun p => lam p ^ 8) atTop (nhds 14)

/-- Evaluation of a degree-≤4 polynomial `c₀ + c₁ t + c₂ t² + c₃ t³ + c₄ t⁴`. -/
def polyEval4 (c₀ c₁ c₂ c₃ c₄ t : ℝ) : ℝ :=
  c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4

/-- Catalan moment expectation `c₀ + c₁ + 2 c₂ + 5 c₃ + 14 c₄`. -/
def momentEval4 (c₀ c₁ c₂ c₃ c₄ : ℝ) : ℝ :=
  c₀ + c₁ + 2 * c₂ + 5 * c₃ + 14 * c₄

lemma primesUpTo_card_pos {x : ℕ} (hx : 2 ≤ x) : 0 < (primesUpTo x).card :=
  Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩

lemma primeAvg_const (c : ℝ) {x : ℕ} (hx : 2 ≤ x) : primeAvg (fun _ => c) x = c := by
  have hpos : (0 : ℝ) < ((primesUpTo x).card : ℝ) := Nat.cast_pos.mpr (primesUpTo_card_pos hx)
  dsimp only [primeAvg]
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hpos.ne']

lemma primeAvg_add (f g : ℕ → ℝ) (x : ℕ) :
    primeAvg (fun p => f p + g p) x = primeAvg f x + primeAvg g x := by
  dsimp only [primeAvg]
  rw [Finset.sum_add_distrib, add_div]

lemma primeAvg_const_mul (c : ℝ) (f : ℕ → ℝ) (x : ℕ) :
    primeAvg (fun p => c * f p) x = c * primeAvg f x := by
  dsimp only [primeAvg]
  rw [← Finset.mul_sum, mul_div_assoc]

lemma primeAvg_mono {f g : ℕ → ℝ} {x : ℕ} (h : ∀ p ∈ primesUpTo x, f p ≤ g p) :
    primeAvg f x ≤ primeAvg g x := by
  dsimp only [primeAvg]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

lemma smallEigenvalueRatio_eq_primeAvg (lam : ℕ → ℝ) (r : ℝ) (x : ℕ) :
    smallEigenvalueRatio lam r x = primeAvg (fun p => if |lam p| < r then (1 : ℝ) else 0) x := by
  dsimp only [smallEigenvalueRatio, primeAvg]
  congr 1
  rw [Finset.sum_boole]

lemma smallEigenvalueRatioLe_eq_primeAvg (lam : ℕ → ℝ) (r : ℝ) (x : ℕ) :
    smallEigenvalueRatioLe lam r x = primeAvg (fun p => if |lam p| ≤ r then (1 : ℝ) else 0) x := by
  dsimp only [smallEigenvalueRatioLe, primeAvg]
  congr 1
  rw [Finset.sum_boole]

lemma primeAvg_poly4_tendsto {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam) (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    Tendsto (primeAvg fun p => polyEval4 c₀ c₁ c₂ c₃ c₄ (lam p ^ 2)) atTop
      (nhds (momentEval4 c₀ c₁ c₂ c₃ c₄)) := by
  have h0 : Tendsto (primeAvg fun _ => c₀) atTop (nhds c₀) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨2, fun x hx => (primeAvg_const c₀ hx).symm⟩)
  have h1 : Tendsto (fun x => c₁ * primeAvg (fun p => lam p ^ 2) x) atTop (nhds (c₁ * 1)) :=
    hM.m2.const_mul c₁
  have h2 : Tendsto (fun x => c₂ * primeAvg (fun p => lam p ^ 4) x) atTop (nhds (c₂ * 2)) :=
    hM.m4.const_mul c₂
  have h3 : Tendsto (fun x => c₃ * primeAvg (fun p => lam p ^ 6) x) atTop (nhds (c₃ * 5)) :=
    hM.m6.const_mul c₃
  have h4 : Tendsto (fun x => c₄ * primeAvg (fun p => lam p ^ 8) x) atTop (nhds (c₄ * 14)) :=
    hM.m8.const_mul c₄
  have hsum := (((h0.add h1).add h2).add h3).add h4
  have hval : c₀ + c₁ * 1 + c₂ * 2 + c₃ * 5 + c₄ * 14 = momentEval4 c₀ c₁ c₂ c₃ c₄ := by
    dsimp only [momentEval4]; ring
  rw [hval] at hsum
  refine hsum.congr fun x => ?_
  have hpow : ∀ p, polyEval4 c₀ c₁ c₂ c₃ c₄ (lam p ^ 2) =
      (((c₀ + c₁ * lam p ^ 2) + c₂ * lam p ^ 4) + c₃ * lam p ^ 6) + c₄ * lam p ^ 8 := by
    intro p; dsimp only [polyEval4]; ring
  simp only [hpow, primeAvg_add, primeAvg_const_mul]

/-! ### Part 1: General Polynomial Minorant & Majorant Density Principles -/

/-- **General Polynomial Minorant Principle**: if a degree-≤4 polynomial `P(t)` satisfies
`P(λ(p)²) ≤ 1_{|λ(p)| < r}` for every prime `p`, then the lower natural density of
`{p prime : |λ(p)| < r}` is at least `momentEval4 c`. -/
theorem density_lb_of_minorant {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam) {r : ℝ}
    (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hmin : ∀ p : ℕ, p.Prime →
      polyEval4 c₀ c₁ c₂ c₃ c₄ (lam p ^ 2) ≤ if |lam p| < r then 1 else 0) :
    ∀ ε > 0, ∀ᶠ x in atTop, momentEval4 c₀ c₁ c₂ c₃ c₄ - ε < smallEigenvalueRatio lam r x := by
  intro ε hε
  have ht := primeAvg_poly4_tendsto hM c₀ c₁ c₂ c₃ c₄
  have hev : ∀ᶠ x in atTop,
      momentEval4 c₀ c₁ c₂ c₃ c₄ - ε < primeAvg (fun p => polyEval4 c₀ c₁ c₂ c₃ c₄ (lam p ^ 2)) x :=
    ht.eventually (Ioi_mem_nhds (by linarith))
  refine hev.mono fun x hx => lt_of_lt_of_le hx ?_
  rw [smallEigenvalueRatio_eq_primeAvg]
  exact primeAvg_mono fun p hp => hmin p (Finset.mem_filter.mp hp).2

/-- `Filter.liminf` formulation of the general polynomial minorant principle. -/
theorem liminf_density_lb_of_minorant {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam) {r : ℝ}
    (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hmin : ∀ p : ℕ, p.Prime →
      polyEval4 c₀ c₁ c₂ c₃ c₄ (lam p ^ 2) ≤ if |lam p| < r then 1 else 0) :
    momentEval4 c₀ c₁ c₂ c₃ c₄ ≤ liminf (smallEigenvalueRatio lam r) atTop := by
  have hcob : IsCoboundedUnder (· ≥ ·) atTop (smallEigenvalueRatio lam r) := by
    refine ⟨1, fun a ha => ?_⟩
    obtain ⟨x, hx⟩ := (Filter.eventually_map.mp ha).exists
    have hle1 : smallEigenvalueRatio lam r x ≤ 1 := by
      dsimp only [smallEigenvalueRatio]
      by_cases h0 : (primesUpTo x).card = 0
      · simp [h0]
      · have hle : ((primesUpTo x).filter fun p => |lam p| < r).card ≤ (primesUpTo x).card :=
          Finset.card_filter_le _ _
        exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))).mpr (by exact_mod_cast hle)
    exact le_trans hx hle1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev := density_lb_of_minorant hM c₀ c₁ c₂ c₃ c₄ hmin ε hε
  have hle : momentEval4 c₀ c₁ c₂ c₃ c₄ - ε ≤ liminf (smallEigenvalueRatio lam r) atTop :=
    Filter.le_liminf_of_le hcob (hev.mono fun x hx => hx.le)
  linarith

/-- **General Polynomial Majorant Principle**: if a degree-≤4 polynomial `Q(t)` satisfies
`1_{|λ(p)| ≤ r} ≤ Q(λ(p)²)` for every prime `p`, then the upper natural density of
`{p prime : |λ(p)| ≤ r}` is at most `momentEval4 c`. -/
theorem density_ub_of_majorant {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam) {r : ℝ}
    (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hmaj : ∀ p : ℕ, p.Prime →
      (if |lam p| ≤ r then (1 : ℝ) else 0) ≤ polyEval4 c₀ c₁ c₂ c₃ c₄ (lam p ^ 2)) :
    ∀ ε > 0, ∀ᶠ x in atTop, smallEigenvalueRatioLe lam r x < momentEval4 c₀ c₁ c₂ c₃ c₄ + ε := by
  intro ε hε
  have ht := primeAvg_poly4_tendsto hM c₀ c₁ c₂ c₃ c₄
  have hev : ∀ᶠ x in atTop,
      primeAvg (fun p => polyEval4 c₀ c₁ c₂ c₃ c₄ (lam p ^ 2)) x < momentEval4 c₀ c₁ c₂ c₃ c₄ + ε :=
    ht.eventually (Iio_mem_nhds (by linarith))
  refine hev.mono fun x hx => lt_of_le_of_lt ?_ hx
  rw [smallEigenvalueRatioLe_eq_primeAvg]
  exact primeAvg_mono fun p hp => hmaj p (Finset.mem_filter.mp hp).2

/-- `Filter.limsup` formulation of the general polynomial majorant principle. -/
theorem limsup_density_ub_of_majorant {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam) {r : ℝ}
    (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hmaj : ∀ p : ℕ, p.Prime →
      (if |lam p| ≤ r then (1 : ℝ) else 0) ≤ polyEval4 c₀ c₁ c₂ c₃ c₄ (lam p ^ 2)) :
    limsup (smallEigenvalueRatioLe lam r) atTop ≤ momentEval4 c₀ c₁ c₂ c₃ c₄ := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (smallEigenvalueRatioLe lam r) := by
    refine ⟨0, fun a ha => ?_⟩
    obtain ⟨x, hx⟩ := (Filter.eventually_map.mp ha).exists
    have hge0 : 0 ≤ smallEigenvalueRatioLe lam r x := by
      dsimp only [smallEigenvalueRatioLe]; positivity
    exact le_trans hge0 hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev := density_ub_of_majorant hM c₀ c₁ c₂ c₃ c₄ hmaj ε hε
  exact Filter.limsup_le_of_le hcob (hev.mono fun x hx => hx.le)

/-! ### Part 2: Unconditional Lower Bounds (Ramakrishnan Degree-1 & Kumari–Sali–Walji Degree-3) -/

/-- Unconditional degree-1 (Ramakrishnan / Markov) lower bound: for `r > 1`,
`liminf d(|λ(p)| < r) ≥ 1 - 1 / r²`. -/
theorem uncond_density_lb_deg1 {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam) {r : ℝ} (hr : 1 < r) :
    1 - 1 / r ^ 2 ≤ liminf (smallEigenvalueRatio lam r) atTop := by
  have hr0 : 0 < r := by linarith
  have hR : 0 < r ^ 2 := sq_pos_of_pos hr0
  have heval : momentEval4 1 (-(1 / r ^ 2)) 0 0 0 = 1 - 1 / r ^ 2 := by
    dsimp only [momentEval4]; ring
  rw [← heval]
  refine liminf_density_lb_of_minorant hM 1 (-(1 / r ^ 2)) 0 0 0 fun p _ => ?_
  have hpe : polyEval4 1 (-(1 / r ^ 2)) 0 0 0 (lam p ^ 2) = 1 - lam p ^ 2 / r ^ 2 := by
    dsimp only [polyEval4]; ring
  rw [hpe]
  split_ifs with hlt
  · have hnn : 0 ≤ lam p ^ 2 / r ^ 2 := div_nonneg (sq_nonneg _) hR.le
    linarith
  · push_neg at hlt
    have hsq : r ^ 2 ≤ lam p ^ 2 := by
      have h1 : r ^ 2 ≤ |lam p| ^ 2 := sq_le_sq' (by linarith) hlt
      simpa [sq_abs] using h1
    have hge1 : 1 ≤ lam p ^ 2 / r ^ 2 := (one_le_div hR).mpr hsq
    linarith

/-- **Unconditional Degree-3 Lower Bound (Kumari–Sali–Walji, `arXiv:2612.36483` Theorem 1.1)**:
for any `r > 0` with `r² < 2`, using the cubic minorant `P₃(t) = (r² - t)(t - a)² / (r² a²)`
at `a = (5 - 2 r²) / (2 - r²)`, we have
`liminf d(|λ(p)| < r) ≥ (-r⁴ + 3 r² - 1) / (r² (5 - 2 r²))`.
This is strictly positive for all `r > (√5 - 1) / 2 ≈ 0.618034` (where `r² > (3 - √5) / 2`). -/
theorem uncond_density_lb_deg3 {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam)
    {r : ℝ} (hr0 : 0 < r) (hr2 : r ^ 2 < 2) :
    (-(r ^ 2) ^ 2 + 3 * r ^ 2 - 1) / (r ^ 2 * (5 - 2 * r ^ 2)) ≤
      liminf (smallEigenvalueRatio lam r) atTop := by
  let R := r ^ 2
  have hR0 : 0 < R := sq_pos_of_pos hr0
  have h2R : 0 < 2 - R := by dsimp only [R]; linarith
  have h5R : 0 < 5 - 2 * R := by dsimp only [R]; linarith
  let a := (5 - 2 * R) / (2 - R)
  have ha_gt_R : R < a := by
    dsimp only [a]
    rw [lt_div_iff₀ h2R]
    nlinarith [sq_nonneg (R - 2)]
  have ha0 : 0 < a := lt_trans hR0 ha_gt_R
  let D := R * a ^ 2
  have hD0 : 0 < D := mul_pos hR0 (sq_pos_of_pos ha0)
  let c₀ := R * a ^ 2 / D
  let c₁ := (-2 * R * a - a ^ 2) / D
  let c₂ := (R + 2 * a) / D
  let c₃ := (-1 : ℝ) / D
  have hfac : ∀ t : ℝ, polyEval4 c₀ c₁ c₂ c₃ 0 t = (R - t) * (t - a) ^ 2 / D := by
    intro t
    dsimp only [polyEval4, c₀, c₁, c₂, c₃]
    field_simp [hD0.ne']
    ring
  have hmom : momentEval4 c₀ c₁ c₂ c₃ 0 = (-(R ^ 2) + 3 * R - 1) / (R * (5 - 2 * R)) := by
    have hstep1 : momentEval4 c₀ c₁ c₂ c₃ 0 = (a ^ 2 * (R - 1) + 2 * a * (2 - R) + 2 * R - 5) / (R * a ^ 2) := by
      dsimp only [momentEval4, c₀, c₁, c₂, c₃, D]
      field_simp [hR0.ne', ha0.ne']
      ring
    rw [hstep1]
    dsimp only [a]
    generalize hA2 : (2 - R : ℝ) = A2 at h2R ⊢
    generalize hA5 : (5 - 2 * R : ℝ) = A5 at h5R ⊢
    field_simp [hR0.ne', h2R.ne', h5R.ne']
    rw [← hA2, ← hA5]
    ring
  rw [show (-(r ^ 2) ^ 2 + 3 * r ^ 2 - 1) / (r ^ 2 * (5 - 2 * r ^ 2)) =
      momentEval4 c₀ c₁ c₂ c₃ 0 from hmom.symm]
  refine liminf_density_lb_of_minorant hM c₀ c₁ c₂ c₃ 0 fun p _ => ?_
  rw [hfac]
  let t := lam p ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  split_ifs with hlt
  · have htR : t < R := by
      have h1 : |lam p| ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (lam p)]) hlt
      simpa [t, R, sq_abs] using h1
    rw [div_le_one hD0]
    have h1 : 0 ≤ R - t := by linarith
    have h2 : R - t ≤ R := by linarith
    have h3 : (t - a) ^ 2 ≤ a ^ 2 := by nlinarith
    have h4 : 0 ≤ (t - a) ^ 2 := sq_nonneg _
    calc (R - t) * (t - a) ^ 2 ≤ R * a ^ 2 := mul_le_mul h2 h3 h4 hR0.le
      _ = D := rfl
  · push_neg at hlt
    have hRt : R ≤ t := by
      have h1 : r ^ 2 ≤ |lam p| ^ 2 := sq_le_sq' (by linarith) hlt
      simpa [t, R, sq_abs] using h1
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) hD0.le

/-- Positivity of the unconditional degree-3 bound above `r₁ = (√5 - 1) / 2`, i.e., `r² > (3 - √5) / 2`. -/
lemma uncond_deg3_pos {r : ℝ} (hr0 : 0 < r) (hlo : (3 - Real.sqrt 5) / 2 < r ^ 2) (hhi : r ^ 2 < 2) :
    0 < (-(r ^ 2) ^ 2 + 3 * r ^ 2 - 1) / (r ^ 2 * (5 - 2 * r ^ 2)) := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hnum : 0 < -(r ^ 2) ^ 2 + 3 * r ^ 2 - 1 := by
    have h1 : 3 - Real.sqrt 5 < 2 * r ^ 2 := by linarith
    have h2 : 2 * r ^ 2 < 3 + Real.sqrt 5 := by nlinarith
    nlinarith
  exact div_pos hnum (mul_pos (sq_pos_of_pos hr0) (by linarith))

/-- Concrete unconditional specialization at `r = 1`: at least `1 / 3` of primes satisfy `|λ(p)| < 1`. -/
theorem uncond_density_lb_at_one {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam) :
    (1 / 3 : ℝ) ≤ liminf (smallEigenvalueRatio lam 1) atTop := by
  have h := uncond_density_lb_deg3 hM (r := 1) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-! ### Part 3: Sharp Ramanujan-Improved Lower Bounds (Under `|λ(p)| ≤ 2`) -/

/-- **Sharp Ramanujan-Improved Degree-4 Lower Bound (Regime A, `(6 - √21) / 5 < r² < 3 / 2`)**:
assuming the Ramanujan bound `∀ p prime, |λ(p)| ≤ 2` (so `λ(p)² ∈ [0, 4]`), the degree-4
minorant `P₄(t) = (r² - t)(4 - t)(t - a)² / (4 r² a²)` at `a = 3 (2 - r²) / (3 - 2 r²)` proves
`liminf d(|λ(p)| < r) ≥ (-5 r⁴ + 12 r² - 3) / (12 r² (2 - r²))`.
This lowers the positivity threshold from `r₁ ≈ 0.6180` down to
`r_Ram = √((6 - √21) / 5) ≈ 0.532433`! -/
theorem ramanujan_density_lb_regimeA {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam)
    (hRam : ∀ p : ℕ, p.Prime → |lam p| ≤ 2)
    {r : ℝ} (hr0 : 0 < r) (hr2 : r ^ 2 < 3 / 2) :
    (-5 * (r ^ 2) ^ 2 + 12 * r ^ 2 - 3) / (12 * r ^ 2 * (2 - r ^ 2)) ≤
      liminf (smallEigenvalueRatio lam r) atTop := by
  let R := r ^ 2
  have hR0 : 0 < R := sq_pos_of_pos hr0
  have h2R : 0 < 2 - R := by dsimp only [R]; linarith
  have h3R : 0 < 3 - 2 * R := by dsimp only [R]; linarith
  let a := 3 * (2 - R) / (3 - 2 * R)
  have ha_gt_R : R < a := by
    dsimp only [a]
    rw [lt_div_iff₀ h3R]
    nlinarith [sq_nonneg (R - 3 / 2)]
  have ha0 : 0 < a := lt_trans hR0 ha_gt_R
  let D := 4 * R * a ^ 2
  have hD0 : 0 < D := mul_pos (mul_pos (by norm_num) hR0) (sq_pos_of_pos ha0)
  let c₀ := 4 * R * a ^ 2 / D
  let c₁ := (-8 * R * a - (4 + R) * a ^ 2) / D
  let c₂ := (4 * R + 2 * (4 + R) * a + a ^ 2) / D
  let c₃ := (-(4 + R) - 2 * a) / D
  let c₄ := (1 : ℝ) / D
  have hfac : ∀ t : ℝ, polyEval4 c₀ c₁ c₂ c₃ c₄ t = (R - t) * (4 - t) * (t - a) ^ 2 / D := by
    intro t
    dsimp only [polyEval4, c₀, c₁, c₂, c₃, c₄]
    field_simp [hD0.ne']
    ring
  have hmom : momentEval4 c₀ c₁ c₂ c₃ c₄ = (-5 * R ^ 2 + 12 * R - 3) / (12 * R * (2 - R)) := by
    have hstep1 : momentEval4 c₀ c₁ c₂ c₃ c₄ =
        (a ^ 2 * (3 * R - 2) + a * (6 - 4 * R) + 3 * R - 6) / (4 * R * a ^ 2) := by
      dsimp only [momentEval4, c₀, c₁, c₂, c₃, c₄, D]
      field_simp [hR0.ne', ha0.ne']
      ring
    rw [hstep1]
    dsimp only [a]
    generalize hA2 : (2 - R : ℝ) = A2 at h2R ⊢
    generalize hA3 : (3 - 2 * R : ℝ) = A3 at h3R ⊢
    field_simp [hR0.ne', h2R.ne', h3R.ne']
    rw [← hA2, ← hA3]
    ring
  rw [show (-5 * (r ^ 2) ^ 2 + 12 * r ^ 2 - 3) / (12 * r ^ 2 * (2 - r ^ 2)) =
      momentEval4 c₀ c₁ c₂ c₃ c₄ from hmom.symm]
  refine liminf_density_lb_of_minorant hM c₀ c₁ c₂ c₃ c₄ fun p hp => ?_
  rw [hfac]
  let t := lam p ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht4 : t ≤ 4 := by
    have h1 : |lam p| ^ 2 ≤ (2 : ℝ) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (lam p)]) (hRam p hp)
    have h2 : lam p ^ 2 ≤ (2 : ℝ) ^ 2 := by simpa [sq_abs] using h1
    dsimp only [t]; linarith
  split_ifs with hlt
  · have htR : t < R := by
      have h1 : |lam p| ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (lam p)]) hlt
      simpa [t, R, sq_abs] using h1
    rw [div_le_one hD0]
    have h1 : 0 ≤ R - t := by linarith
    have h2 : R - t ≤ R := by linarith
    have h3 : 0 ≤ 4 - t := by linarith
    have h4 : 4 - t ≤ 4 := by linarith
    have h5 : 0 ≤ (t - a) ^ 2 := sq_nonneg _
    have h6 : (t - a) ^ 2 ≤ a ^ 2 := by nlinarith
    have h12 : (R - t) * (4 - t) ≤ R * 4 := mul_le_mul h2 h4 h3 hR0.le
    have h12nn : 0 ≤ (R - t) * (4 - t) := mul_nonneg h1 h3
    calc (R - t) * (4 - t) * (t - a) ^ 2 ≤ (R * 4) * a ^ 2 :=
          mul_le_mul h12 h6 h5 (mul_nonneg hR0.le (by norm_num))
      _ = D := by dsimp only [D]; ring
  · push_neg at hlt
    have hRt : R ≤ t := by
      have h1 : r ^ 2 ≤ |lam p| ^ 2 := sq_le_sq' (by linarith) hlt
      simpa [t, R, sq_abs] using h1
    have hnum : (R - t) * (4 - t) * (t - a) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        (sq_nonneg _)
    exact div_nonpos_of_nonpos_of_nonneg hnum hD0.le

/-- Positivity of the Ramanujan Regime-A bound above `r_Ram = √((6 - √21) / 5) ≈ 0.532433`. -/
lemma ramanujan_regimeA_pos {r : ℝ} (hr0 : 0 < r)
    (hlo : (6 - Real.sqrt 21) / 5 < r ^ 2) (hhi : r ^ 2 < 3 / 2) :
    0 < (-5 * (r ^ 2) ^ 2 + 12 * r ^ 2 - 3) / (12 * r ^ 2 * (2 - r ^ 2)) := by
  have h21 : (Real.sqrt 21) ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hs21 : 4 < Real.sqrt 21 := by
    have : (4 : ℝ) ^ 2 < (Real.sqrt 21) ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg 21]
  have hnum : 0 < -5 * (r ^ 2) ^ 2 + 12 * r ^ 2 - 3 := by
    have h1 : 6 - Real.sqrt 21 < 5 * r ^ 2 := by linarith
    have h2 : 5 * r ^ 2 < 6 + Real.sqrt 21 := by linarith
    nlinarith
  exact div_pos hnum (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr0)) (by linarith))

/-- **Strict Improvement Under Ramanujan**: on the entire sub-unit regime `0 < r < 1`
(and in particular on `(3 - √5) / 2 < r² < 1`), the Ramanujan degree-4 lower bound strictly
beats the unconditional degree-3 Kumari–Sali–Walji lower bound by
`(1 - r²) (3 - r²) (3 - 2 r²) / (12 r² (2 - r²) (5 - 2 r²)) > 0`. -/
theorem ramanujan_strictly_improves_uncond {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (-(r ^ 2) ^ 2 + 3 * r ^ 2 - 1) / (r ^ 2 * (5 - 2 * r ^ 2)) <
      (-5 * (r ^ 2) ^ 2 + 12 * r ^ 2 - 3) / (12 * r ^ 2 * (2 - r ^ 2)) := by
  let R := r ^ 2
  have hR0 : 0 < R := sq_pos_of_pos hr0
  have hR1 : R < 1 := by dsimp only [R]; nlinarith
  have h2R : 0 < 2 - R := by linarith
  have h5R : 0 < 5 - 2 * R := by linarith
  have hdiff : (-5 * R ^ 2 + 12 * R - 3) / (12 * R * (2 - R)) -
      (-(R ^ 2) + 3 * R - 1) / (R * (5 - 2 * R)) =
      (1 - R) * (3 - R) * (3 - 2 * R) / (12 * R * (2 - R) * (5 - 2 * R)) := by
    generalize hA2 : (2 - R : ℝ) = A2 at h2R ⊢
    generalize hA5 : (5 - 2 * R : ℝ) = A5 at h5R ⊢
    field_simp [hR0.ne', h2R.ne', h5R.ne']
    rw [← hA2, ← hA5]
    ring
  have hpos : 0 < (1 - R) * (3 - R) * (3 - 2 * R) / (12 * R * (2 - R) * (5 - 2 * R)) :=
    div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      (mul_pos (mul_pos (mul_pos (by norm_num) hR0) h2R) h5R)
  change (-(R ^ 2) + 3 * R - 1) / (R * (5 - 2 * R)) < (-5 * R ^ 2 + 12 * R - 3) / (12 * R * (2 - R))
  linarith

/-- Concrete Ramanujan corollary at `r = 3 / 5 = 0.6` (strictly below the unconditional
threshold `r₁ ≈ 0.6180`, where the unconditional degree-3 bound gives `0`):
at least `35 / 369 ≈ 9.485%` of all primes satisfy `|λ(p)| < 3 / 5`! -/
theorem ramanujan_density_lb_at_three_fifths {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam)
    (hRam : ∀ p : ℕ, p.Prime → |lam p| ≤ 2) :
    (35 / 369 : ℝ) ≤ liminf (smallEigenvalueRatio lam (3 / 5)) atTop := by
  have h := ramanujan_density_lb_regimeA hM hRam (r := 3 / 5) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- **Sharp Ramanujan-Improved Degree-4 Lower Bound (Regime B, `2 < r² < 4`)**:
assuming `∀ p prime, |λ(p)| ≤ 2`, using the exact degree-4 Markov–Krein minorant
`P_B(t) = 1 - t (t - g)² (c t + d) = (R - t)(4 - t)(q₂ t² + q₁ t + q₀)` with
`g = 3 (R - 2) / (2 R - 3)` (`R = r²`), we obtain
`liminf d(|λ(p)| < r) ≥ 1 - 3 / (R (2 R² - 6 R + 6)(4 - R)) - (R - 1)(3 - R) / (4 (5 R - 6)(4 - R))`. -/
theorem ramanujan_density_lb_regimeB {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam)
    (hRam : ∀ p : ℕ, p.Prime → |lam p| ≤ 2)
    {r : ℝ} (hr0 : 0 < r) (hr_lo : 2 < r ^ 2) (hr_hi : r ^ 2 < 4) :
    1 - 3 / (r ^ 2 * (2 * (r ^ 2) ^ 2 - 6 * r ^ 2 + 6) * (4 - r ^ 2)) -
      (r ^ 2 - 1) * (3 - r ^ 2) / (4 * (5 * r ^ 2 - 6) * (4 - r ^ 2)) ≤
      liminf (smallEigenvalueRatio lam r) atTop := by
  let R := r ^ 2
  have hR2 : 2 < R := hr_lo
  have hR4 : R < 4 := hr_hi
  have hR0 : 0 < R := by linarith
  have h4R : 0 < 4 - R := by linarith
  have h2R3 : 0 < 2 * R - 3 := by linarith
  have h5R6 : 0 < 5 * R - 6 := by linarith
  have hQ_pos : 0 < 2 * R ^ 2 - 6 * R + 6 := by nlinarith [sq_nonneg (R - 3 / 2)]
  let g := 3 * (R - 2) / (2 * R - 3)
  have hRg_eq : R - g = (2 * R ^ 2 - 6 * R + 6) / (2 * R - 3) := by
    dsimp only [g]
    generalize hT : (2 * R - 3 : ℝ) = T at h2R3 ⊢
    field_simp [h2R3.ne']; rw [← hT]; ring
  have h4g_eq : 4 - g = (5 * R - 6) / (2 * R - 3) := by
    dsimp only [g]
    generalize hT : (2 * R - 3 : ℝ) = T at h2R3 ⊢
    field_simp [h2R3.ne']; rw [← hT]; ring
  have hRg0 : 0 < R - g := by rw [hRg_eq]; exact div_pos hQ_pos h2R3
  have h4g0 : 0 < 4 - g := by rw [h4g_eq]; exact div_pos h5R6 h2R3
  let vR := 1 / (R * (R - g) ^ 2)
  let v4 := 1 / (4 * (4 - g) ^ 2)
  have hvR0 : 0 < vR := div_pos one_pos (mul_pos hR0 (sq_pos_of_pos hRg0))
  have hv40 : 0 < v4 := div_pos one_pos (mul_pos (by norm_num) (sq_pos_of_pos h4g0))
  have hv4_lt_vR : v4 < vR := by
    dsimp only [v4, vR]
    rw [div_lt_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos h4g0)) (mul_pos hR0 (sq_pos_of_pos hRg0))]
    simp only [one_mul]
    have hsq : (R - g) ^ 2 < (4 - g) ^ 2 := by nlinarith
    nlinarith
  let c := (v4 - vR) / (4 - R)
  let d := vR - c * R
  have hc_neg : c < 0 := div_neg_of_neg_of_pos (by linarith) h4R
  have h4c_d : 4 * c + d = v4 := by
    dsimp only [d, c]; field_simp [h4R.ne']; ring
  let q2 := -c
  let q0 := 1 / (4 * R)
  let q1 := -(R + 4) * c - d + 2 * g * c
  have hq2_pos : 0 < q2 := by dsimp only [q2]; linarith
  have hq0_pos : 0 < q0 := div_pos one_pos (by linarith)
  have hq1_pos : 0 < q1 := by
    let u := R - 2
    have hu0 : 0 < u := by dsimp only [u]; linarith
    have hu2 : 0 < 2 - u := by dsimp only [u]; linarith
    have hq1_formula : q1 = (2 * R - 3) * (12 + 26 * u + 13 * u ^ 2 + 12 * u ^ 3 + 16 * u ^ 4 + 2 * u ^ 5) /
        (R * (2 * R ^ 2 - 6 * R + 6) ^ 2 * (5 * R - 6) ^ 2) := by
      dsimp only [q1, d, c, v4, vR, u]
      rw [hRg_eq, h4g_eq]
      dsimp only [g]
      generalize hQ : (2 * R ^ 2 - 6 * R + 6 : ℝ) = Q at hQ_pos ⊢
      generalize hS : (5 * R - 6 : ℝ) = S at h5R6 ⊢
      generalize hT : (2 * R - 3 : ℝ) = T at h2R3 ⊢
      generalize hF : (4 - R : ℝ) = F at h4R ⊢
      field_simp [hR0.ne', h4R.ne', h2R3.ne', h5R6.ne', hQ_pos.ne']
      rw [← hQ, ← hS, ← hT, ← hF]
      ring
    rw [hq1_formula]
    have hpoly_pos : 0 < 12 + 26 * u + 13 * u ^ 2 + 12 * u ^ 3 + 16 * u ^ 4 + 2 * u ^ 5 := by positivity
    exact div_pos (mul_pos h2R3 hpoly_pos)
      (mul_pos (mul_pos hR0 (sq_pos_of_pos hQ_pos)) (sq_pos_of_pos h5R6))
  let c₀ : ℝ := 1
  let c₁ : ℝ := -(g ^ 2 * d)
  let c₂ : ℝ := -(g ^ 2 * c - 2 * g * d)
  let c₃ : ℝ := -(d - 2 * g * c)
  let c₄ : ℝ := -c
  have hform1 : ∀ t : ℝ, polyEval4 c₀ c₁ c₂ c₃ c₄ t = 1 - t * (t - g) ^ 2 * (c * t + d) := by
    intro t; dsimp only [polyEval4, c₀, c₁, c₂, c₃, c₄]; ring
  have hform2 : ∀ t : ℝ, polyEval4 c₀ c₁ c₂ c₃ c₄ t = (R - t) * (4 - t) * (q2 * t ^ 2 + q1 * t + q0) := by
    intro t
    rw [hform1]
    have hP_R : R * (R - g) ^ 2 * (c * R + d) = 1 := by
      have h1 : c * R + d = vR := by dsimp only [d]; ring
      rw [h1]; dsimp only [vR]; field_simp [hR0.ne', hRg0.ne']
    have hP_4 : 4 * (4 - g) ^ 2 * (c * 4 + d) = 1 := by
      have h1 : c * 4 + d = v4 := by linarith
      rw [h1]; dsimp only [v4]; field_simp [h4g0.ne']
    -- Both sides are degree-4 polynomials agreeing at coefficients of t⁴, t³, t⁰ and at t = R, t = 4!
    have hden_ne : (R * (R - g) ^ 2) * (4 * (4 - g) ^ 2) * (4 - R) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hR0.ne' (pow_ne_zero 2 hRg0.ne'))
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 h4g0.ne'))) h4R.ne'
    dsimp only [q2, q1, q0, d, c, v4, vR]
    field_simp [hR0.ne', h4R.ne', hRg0.ne', h4g0.ne']
    ring
  have hmom : momentEval4 c₀ c₁ c₂ c₃ c₄ =
      1 - 3 / (R * (2 * R ^ 2 - 6 * R + 6) * (4 - R)) -
        (R - 1) * (3 - R) / (4 * (5 * R - 6) * (4 - R)) := by
    dsimp only [momentEval4, c₀, c₁, c₂, c₃, c₄, d, c, v4, vR]
    rw [hRg_eq, h4g_eq]
    dsimp only [g]
    generalize hQ : (2 * R ^ 2 - 6 * R + 6 : ℝ) = Q at hQ_pos ⊢
    generalize hS : (5 * R - 6 : ℝ) = S at h5R6 ⊢
    generalize hT : (2 * R - 3 : ℝ) = T at h2R3 ⊢
    generalize hF : (4 - R : ℝ) = F at h4R ⊢
    field_simp [hR0.ne', h4R.ne', h2R3.ne', h5R6.ne', hQ_pos.ne']
    rw [← hQ, ← hS, ← hT, ← hF]
    ring
  rw [show 1 - 3 / (r ^ 2 * (2 * (r ^ 2) ^ 2 - 6 * r ^ 2 + 6) * (4 - r ^ 2)) -
      (r ^ 2 - 1) * (3 - r ^ 2) / (4 * (5 * r ^ 2 - 6) * (4 - r ^ 2)) =
      momentEval4 c₀ c₁ c₂ c₃ c₄ from hmom.symm]
  refine liminf_density_lb_of_minorant hM c₀ c₁ c₂ c₃ c₄ fun p hp => ?_
  let t := lam p ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht4 : t ≤ 4 := by
    have h1 : |lam p| ^ 2 ≤ (2 : ℝ) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (lam p)]) (hRam p hp)
    have h2 : lam p ^ 2 ≤ (2 : ℝ) ^ 2 := by simpa [sq_abs] using h1
    dsimp only [t]; linarith
  split_ifs with hlt
  · rw [hform1]
    have hlin : 0 ≤ c * t + d := by nlinarith
    have hnn : 0 ≤ t * (t - g) ^ 2 * (c * t + d) :=
      mul_nonneg (mul_nonneg ht0 (sq_nonneg _)) hlin
    linarith
  · push_neg at hlt
    rw [hform2]
    have hRt : R ≤ t := by
      have h1 : r ^ 2 ≤ |lam p| ^ 2 := sq_le_sq' (by linarith) hlt
      simpa [t, R, sq_abs] using h1
    have hq_pos : 0 ≤ q2 * t ^ 2 + q1 * t + q0 := by positivity
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hq_pos

/-- Concrete Ramanujan corollary at `r = √3`: at least `5 / 6 ≈ 83.33%` of all primes satisfy
`|λ(p)| < √3` (improving Ramakrishnan's unconditional `2 / 3 ≈ 66.67%` by `+16.67%`)! -/
theorem ramanujan_density_lb_at_sqrt_three {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam)
    (hRam : ∀ p : ℕ, p.Prime → |lam p| ≤ 2) :
    (5 / 6 : ℝ) ≤ liminf (smallEigenvalueRatio lam (Real.sqrt 3)) atTop := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h := ramanujan_density_lb_regimeB hM hRam (r := Real.sqrt 3)
    (Real.sqrt_pos.mpr (by norm_num)) (by rw [hsq]; norm_num) (by rw [hsq]; norm_num)
  rw [hsq] at h
  norm_num at h
  exact h

/-! ### Part 4: Unconditional Upper Bounds on Small and Zero Hecke Eigenvalues -/

/-- **Unconditional Small-Eigenvalue Upper Bound**: for any `0 ≤ r < 1`, using the nonnegative
degree-4 majorant `Q(t) = (t - 1)² (t - 3)² / ((1 - r²)² (3 - r²)²)`, we prove
`limsup d(|λ(p)| ≤ r) ≤ 3 / ((1 - r²)² (3 - r²)²)`. -/
theorem uncond_small_eigenvalue_ub {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    limsup (smallEigenvalueRatioLe lam r) atTop ≤ 3 / ((1 - r ^ 2) ^ 2 * (3 - r ^ 2) ^ 2) := by
  let R := r ^ 2
  have hR0 : 0 ≤ R := sq_nonneg r
  have hR1 : R < 1 := by dsimp only [R]; nlinarith
  have h1R : 0 < 1 - R := by linarith
  have h3R : 0 < 3 - R := by linarith
  let D := (1 - R) ^ 2 * (3 - R) ^ 2
  have hD0 : 0 < D := mul_pos (sq_pos_of_pos h1R) (sq_pos_of_pos h3R)
  let c₀ : ℝ := 9 / D
  let c₁ : ℝ := -24 / D
  let c₂ : ℝ := 22 / D
  let c₃ : ℝ := -8 / D
  let c₄ : ℝ := 1 / D
  have hfac : ∀ t : ℝ, polyEval4 c₀ c₁ c₂ c₃ c₄ t = (t - 1) ^ 2 * (t - 3) ^ 2 / D := by
    intro t; dsimp only [polyEval4, c₀, c₁, c₂, c₃, c₄]; field_simp [hD0.ne']; ring
  have hmom : momentEval4 c₀ c₁ c₂ c₃ c₄ = 3 / D := by
    dsimp only [momentEval4, c₀, c₁, c₂, c₃, c₄]; field_simp [hD0.ne']; ring
  rw [show 3 / ((1 - r ^ 2) ^ 2 * (3 - r ^ 2) ^ 2) = momentEval4 c₀ c₁ c₂ c₃ c₄ from hmom.symm]
  refine limsup_density_ub_of_majorant hM c₀ c₁ c₂ c₃ c₄ fun p _ => ?_
  rw [hfac]
  let t := lam p ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  split_ifs with hle
  · have htR : t ≤ R := by
      have h1 : |lam p| ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [abs_nonneg (lam p)]) hle
      simpa [t, R, sq_abs] using h1
    rw [one_le_div hD0]
    have h1 : (1 - R) ^ 2 ≤ (t - 1) ^ 2 := by nlinarith
    have h2 : (3 - R) ^ 2 ≤ (t - 3) ^ 2 := by nlinarith
    exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hD0.le

/-- **Unconditional Zero-Eigenvalue Upper Bound** (Lang–Trotter density for `λ_f(p) = 0`):
at most `1 / 3` of all primes satisfy `λ_f(p) = 0`! -/
theorem uncond_zero_eigenvalue_ub {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam) :
    limsup (smallEigenvalueRatioLe lam 0) atTop ≤ (1 / 3 : ℝ) := by
  have h := uncond_small_eigenvalue_ub hM (r := 0) le_rfl (by norm_num)
  norm_num at h
  exact h

end MaassDensity
#print axioms MaassDensity.density_lb_of_minorant
#print axioms MaassDensity.liminf_density_lb_of_minorant
#print axioms MaassDensity.density_ub_of_majorant
#print axioms MaassDensity.limsup_density_ub_of_majorant
#print axioms MaassDensity.uncond_density_lb_deg1
#print axioms MaassDensity.uncond_density_lb_deg3
#print axioms MaassDensity.uncond_density_lb_at_one
#print axioms MaassDensity.ramanujan_density_lb_regimeA
#print axioms MaassDensity.ramanujan_strictly_improves_uncond
#print axioms MaassDensity.ramanujan_density_lb_at_three_fifths
#print axioms MaassDensity.ramanujan_density_lb_regimeB
#print axioms MaassDensity.ramanujan_density_lb_at_sqrt_three
#print axioms MaassDensity.uncond_small_eigenvalue_ub
#print axioms MaassDensity.uncond_zero_eigenvalue_ub
