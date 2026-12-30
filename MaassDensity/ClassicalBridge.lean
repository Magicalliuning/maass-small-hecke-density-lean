/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import MaassDensity.MomentMethod
import Functoriality.SmallRank.Statements.MaassForms.Classical

/-!
# Classical Maass Cusp Form Bridge (`constantterm/gln` Interface)

Connects the pure-Mathlib moment-method density bounds in `MaassDensity.MomentMethod`
to the verbatim `constantterm/gln` definitions in
`Functoriality.SmallRank.Statements.MaassForms.Classical` (`MaassForm.IsMaass`,
`MaassForm.IsMaassCuspFormGamma0`, `MaassForm.hecke`, `MaassForm.Ramanujan`,
and `MaassForm.Selberg`).

Every theorem here takes `MaassForm.Ramanujan` or `MaassForm.Selberg` as an explicit
upstream premise (discharged unconditionally in `MaassDensity.Closed` via
`AutomorphicTensorProduct.selberg_and_ramanujan_maass` from `constantterm/gln`).
-/

noncomputable section
namespace MaassDensity
open Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

/-- A classical weight-zero Hecke–Maass cusp form `f` for `SL₂(ℤ)` (`Γ₀(1)`, trivial
nebentypus `χ = 1`) with real prime-indexed Hecke eigenvalues `ev p`. -/
structure ClassicalSL2ZHeckeMaass (lam : ℂ) (f : ℍ → ℂ) (ev : ℕ → ℝ) : Prop where
  cuspForm : MaassForm.IsMaassCuspFormGamma0 1 (1 : DirichletCharacter ℂ 1) lam f
  heckeEig : ∀ (p : ℕ) (hp : p.Prime) (z : ℍ),
    MaassForm.hecke (1 : DirichletCharacter ℂ 1) p hp.pos f z = (ev p : ℂ) * f z

/-- Extracting `|ev p| ≤ 2` for every prime `p` from `MaassForm.Ramanujan`. -/
theorem ramanujan_bound_sl2z (hRam : MaassForm.Ramanujan)
    {lam : ℂ} {f : ℍ → ℂ} {ev : ℕ → ℝ} (hf : ClassicalSL2ZHeckeMaass lam f ev) :
    ∀ p : ℕ, p.Prime → |ev p| ≤ 2 := by
  intro p hp
  have h1 : (1 : ℕ) ≠ 0 := one_ne_zero
  have hnd : ¬ p ∣ 1 := by
    intro hd; exact hp.ne_one (Nat.dvd_one.mp hd)
  have hnorm : ‖(ev p : ℂ)‖ ≤ 2 :=
    hRam 1 (1 : DirichletCharacter ℂ 1) lam f p hp (ev p : ℂ) h1 hnd hf.cuspForm (hf.heckeEig p hp)
  simpa [Complex.norm_real] using hnorm

/-- **B10B Main Theorem (Regime A, `(6 - √21) / 5 < r² < 3 / 2`)**:
for any classical weight-zero Hecke–Maass cusp form `f` for `SL₂(ℤ)` with real Hecke
eigenvalues `ev` satisfying the known even moment asymptotics `HasEvenMoments4 ev`,
`MaassForm.Ramanujan` implies the sharp degree-4 lower bound
`liminf d(|ev p| < r) ≥ (-5 r⁴ + 12 r² - 3) / (12 r² (2 - r²))`. -/
theorem sl2z_maass_small_hecke_density_regimeA (hRam : MaassForm.Ramanujan)
    {lam : ℂ} {f : ℍ → ℂ} {ev : ℕ → ℝ}
    (hf : ClassicalSL2ZHeckeMaass lam f ev) (hM : HasEvenMoments4 ev)
    {r : ℝ} (hr0 : 0 < r) (hr2 : r ^ 2 < 3 / 2) :
    (-5 * (r ^ 2) ^ 2 + 12 * r ^ 2 - 3) / (12 * r ^ 2 * (2 - r ^ 2)) ≤
      liminf (smallEigenvalueRatio ev r) atTop :=
  ramanujan_density_lb_regimeA hM (ramanujan_bound_sl2z hRam hf) hr0 hr2

/-- **B10B Concrete Sub-Threshold Theorem (`r = 3 / 5 = 0.6 < (√5 - 1) / 2`)**:
at least `35 / 369 ≈ 9.485%` of all primes satisfy `|λ_f(p)| < 3 / 5`! -/
theorem sl2z_maass_small_hecke_density_three_fifths (hRam : MaassForm.Ramanujan)
    {lam : ℂ} {f : ℍ → ℂ} {ev : ℕ → ℝ}
    (hf : ClassicalSL2ZHeckeMaass lam f ev) (hM : HasEvenMoments4 ev) :
    (35 / 369 : ℝ) ≤ liminf (smallEigenvalueRatio ev (3 / 5)) atTop :=
  ramanujan_density_lb_at_three_fifths hM (ramanujan_bound_sl2z hRam hf)

/-- **B10B Main Theorem (Regime B, `2 < r² < 4`)**:
for any classical weight-zero Hecke–Maass cusp form `f` for `SL₂(ℤ)` with `HasEvenMoments4 ev`,
`MaassForm.Ramanujan` implies the sharp Markov–Krein degree-4 lower bound on `2 < r² < 4`. -/
theorem sl2z_maass_small_hecke_density_regimeB (hRam : MaassForm.Ramanujan)
    {lam : ℂ} {f : ℍ → ℂ} {ev : ℕ → ℝ}
    (hf : ClassicalSL2ZHeckeMaass lam f ev) (hM : HasEvenMoments4 ev)
    {r : ℝ} (hr0 : 0 < r) (hr_lo : 2 < r ^ 2) (hr_hi : r ^ 2 < 4) :
    1 - 3 / (r ^ 2 * (2 * (r ^ 2) ^ 2 - 6 * r ^ 2 + 6) * (4 - r ^ 2)) -
      (r ^ 2 - 1) * (3 - r ^ 2) / (4 * (5 * r ^ 2 - 6) * (4 - r ^ 2)) ≤
      liminf (smallEigenvalueRatio ev r) atTop :=
  ramanujan_density_lb_regimeB hM (ramanujan_bound_sl2z hRam hf) hr0 hr_lo hr_hi

/-- **B10B Concrete Theorem at `r = √3`**: at least `5 / 6` of primes satisfy `|λ_f(p)| < √3`. -/
theorem sl2z_maass_small_hecke_density_sqrt_three (hRam : MaassForm.Ramanujan)
    {lam : ℂ} {f : ℍ → ℂ} {ev : ℕ → ℝ}
    (hf : ClassicalSL2ZHeckeMaass lam f ev) (hM : HasEvenMoments4 ev) :
    (5 / 6 : ℝ) ≤ liminf (smallEigenvalueRatio ev (Real.sqrt 3)) atTop :=
  ramanujan_density_lb_at_sqrt_three hM (ramanujan_bound_sl2z hRam hf)

/-! ### Classical Congruence-Subgroup Selberg Spectral Gap `λ₁ ≥ 1 / 4` Interface -/

/-- Selberg's `λ₁ ≥ 1 / 4` eigenvalue conjecture for any congruence subgroup `Γ ≤ SL₂(ℤ)`. -/
theorem selberg_eigenvalue_ge_quarter (hSel : MaassForm.Selberg)
    (Γ : Subgroup SL(2, ℤ)) (hΓ : IsCongruenceSubgroup Γ)
    (lam : ℂ) (f : ℍ → ℂ) (hf : MaassForm.IsMaass Γ lam f) :
    ∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x :=
  hSel Γ lam f hΓ hf

/-- Selberg's `λ₁ ≥ 1 / 4` specialized to `Γ₀(N)` (`N ≥ 1`). -/
theorem selberg_gamma0_ge_quarter (hSel : MaassForm.Selberg)
    (N : ℕ) (hN : N ≠ 0) (lam : ℂ) (f : ℍ → ℂ)
    (hf : MaassForm.IsMaass (Gamma0 N) lam f) :
    ∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x := by
  haveI : NeZero N := ⟨hN⟩
  exact hSel (Gamma0 N) lam f (Gamma0_is_congruence N) hf

/-- Selberg's `λ₁ ≥ 1 / 4` specialized to `Γ₁(N)` (`N ≥ 1`). -/
theorem selberg_gamma1_ge_quarter (hSel : MaassForm.Selberg)
    (N : ℕ) (hN : N ≠ 0) (lam : ℂ) (f : ℍ → ℂ)
    (hf : MaassForm.IsMaass (Gamma1 N) lam f) :
    ∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x := by
  haveI : NeZero N := ⟨hN⟩
  exact hSel (Gamma1 N) lam f (Gamma1_is_congruence N) hf

/-- Selberg's `λ₁ ≥ 1 / 4` specialized to any classical `Γ₀(N)` Maass cusp form with nebentypus `χ`. -/
theorem selberg_maass_cusp_form_gamma0_ge_quarter (hSel : MaassForm.Selberg)
    (N : ℕ) (hN : N ≠ 0) (χ : DirichletCharacter ℂ N) (lam : ℂ) (f : ℍ → ℂ)
    (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) :
    ∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x := by
  haveI : NeZero N := ⟨hN⟩
  exact hSel (Gamma1 N) lam f (Gamma1_is_congruence N) hf.toIsMaass

end MaassDensity
#print axioms MaassDensity.ramanujan_bound_sl2z
#print axioms MaassDensity.sl2z_maass_small_hecke_density_regimeA
#print axioms MaassDensity.sl2z_maass_small_hecke_density_three_fifths
#print axioms MaassDensity.sl2z_maass_small_hecke_density_regimeB
#print axioms MaassDensity.sl2z_maass_small_hecke_density_sqrt_three
#print axioms MaassDensity.selberg_eigenvalue_ge_quarter
#print axioms MaassDensity.selberg_gamma0_ge_quarter
#print axioms MaassDensity.selberg_gamma1_ge_quarter
#print axioms MaassDensity.selberg_maass_cusp_form_gamma0_ge_quarter
