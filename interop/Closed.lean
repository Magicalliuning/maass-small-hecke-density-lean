/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
module

import MaassDensity.ClassicalBridge
import Functoriality.SmallRank.Assembly.TensorProduct.Main

/-!
# Unconditional Closure via `constantterm/gln` (`AutomorphicTensorProduct.selberg_and_ramanujan_maass`)

Discharges `MaassForm.Ramanujan` and `MaassForm.Selberg` unconditionally using
`AutomorphicTensorProduct.selberg_and_ramanujan_maass` from `constantterm/gln`
(MIT-verified at `~drew/gln/`, 5/8 including `Lean paranoid` PASS).
-/

noncomputable section
namespace MaassDensity.Unconditional
open Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

theorem maass_selberg : MaassForm.Selberg :=
  AutomorphicTensorProduct.selberg_and_ramanujan_maass.1.1

theorem maass_ramanujan : MaassForm.Ramanujan :=
  AutomorphicTensorProduct.selberg_and_ramanujan_maass.1.2

theorem sl2z_maass_small_hecke_density_regimeA
    {lam : ℂ} {f : ℍ → ℂ} {ev : ℕ → ℝ}
    (hf : ClassicalSL2ZHeckeMaass lam f ev) (hM : HasEvenMoments4 ev)
    {r : ℝ} (hr0 : 0 < r) (hr2 : r ^ 2 < 3 / 2) :
    (-5 * (r ^ 2) ^ 2 + 12 * r ^ 2 - 3) / (12 * r ^ 2 * (2 - r ^ 2)) ≤
      liminf (smallEigenvalueRatio ev r) atTop :=
  MaassDensity.sl2z_maass_small_hecke_density_regimeA maass_ramanujan hf hM hr0 hr2

theorem sl2z_maass_small_hecke_density_three_fifths
    {lam : ℂ} {f : ℍ → ℂ} {ev : ℕ → ℝ}
    (hf : ClassicalSL2ZHeckeMaass lam f ev) (hM : HasEvenMoments4 ev) :
    (35 / 369 : ℝ) ≤ liminf (smallEigenvalueRatio ev (3 / 5)) atTop :=
  MaassDensity.sl2z_maass_small_hecke_density_three_fifths maass_ramanujan hf hM

theorem sl2z_maass_small_hecke_density_regimeB
    {lam : ℂ} {f : ℍ → ℂ} {ev : ℕ → ℝ}
    (hf : ClassicalSL2ZHeckeMaass lam f ev) (hM : HasEvenMoments4 ev)
    {r : ℝ} (hr0 : 0 < r) (hr_lo : 2 < r ^ 2) (hr_hi : r ^ 2 < 4) :
    1 - 3 / (r ^ 2 * (2 * (r ^ 2) ^ 2 - 6 * r ^ 2 + 6) * (4 - r ^ 2)) -
      (r ^ 2 - 1) * (3 - r ^ 2) / (4 * (5 * r ^ 2 - 6) * (4 - r ^ 2)) ≤
      liminf (smallEigenvalueRatio ev r) atTop :=
  MaassDensity.sl2z_maass_small_hecke_density_regimeB maass_ramanujan hf hM hr0 hr_lo hr_hi

theorem sl2z_maass_small_hecke_density_sqrt_three
    {lam : ℂ} {f : ℍ → ℂ} {ev : ℕ → ℝ}
    (hf : ClassicalSL2ZHeckeMaass lam f ev) (hM : HasEvenMoments4 ev) :
    (5 / 6 : ℝ) ≤ liminf (smallEigenvalueRatio ev (Real.sqrt 3)) atTop :=
  MaassDensity.sl2z_maass_small_hecke_density_sqrt_three maass_ramanujan hf hM

theorem selberg_eigenvalue_ge_quarter
    (Γ : Subgroup SL(2, ℤ)) (hΓ : IsCongruenceSubgroup Γ)
    (lam : ℂ) (f : ℍ → ℂ) (hf : MaassForm.IsMaass Γ lam f) :
    ∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x :=
  MaassDensity.selberg_eigenvalue_ge_quarter maass_selberg Γ hΓ lam f hf

theorem selberg_gamma0_ge_quarter
    (N : ℕ) (hN : N ≠ 0) (lam : ℂ) (f : ℍ → ℂ)
    (hf : MaassForm.IsMaass (Gamma0 N) lam f) :
    ∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x :=
  MaassDensity.selberg_gamma0_ge_quarter maass_selberg N hN lam f hf

end MaassDensity.Unconditional
#print axioms MaassDensity.Unconditional.sl2z_maass_small_hecke_density_regimeA
#print axioms MaassDensity.Unconditional.sl2z_maass_small_hecke_density_three_fifths
#print axioms MaassDensity.Unconditional.sl2z_maass_small_hecke_density_regimeB
#print axioms MaassDensity.Unconditional.sl2z_maass_small_hecke_density_sqrt_three
#print axioms MaassDensity.Unconditional.selberg_eigenvalue_ge_quarter
#print axioms MaassDensity.Unconditional.selberg_gamma0_ge_quarter
