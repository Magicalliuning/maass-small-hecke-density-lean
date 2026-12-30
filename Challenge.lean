/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Functoriality.SmallRank.Statements.MaassForms.Classical

/-!
# Challenge Statements: Density of Small Hecke Eigenvalues of Maass Cusp Forms
# (`arXiv:2612.36483v1`) & Classical Congruence-Subgroup Selberg Spectral Gap

Imports only native Mathlib and the 1-file pure-Mathlib statement interface
`Functoriality.SmallRank.Statements.MaassForms.Classical` from `constantterm/gln`
(`commit 9924a353b78b2920c20fdf585ae0e302d6206451`).
-/

noncomputable section
namespace MaassDensity
open Filter Topology UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

def primesUpTo (x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter Nat.Prime

def primeAvg (g : ℕ → ℝ) (x : ℕ) : ℝ :=
  (∑ p ∈ primesUpTo x, g p) / ((primesUpTo x).card : ℝ)

def smallEigenvalueRatio (lam : ℕ → ℝ) (r : ℝ) (x : ℕ) : ℝ :=
  (((primesUpTo x).filter fun p => |lam p| < r).card : ℝ) / ((primesUpTo x).card : ℝ)

def smallEigenvalueRatioLe (lam : ℕ → ℝ) (r : ℝ) (x : ℕ) : ℝ :=
  (((primesUpTo x).filter fun p => |lam p| ≤ r).card : ℝ) / ((primesUpTo x).card : ℝ)

structure HasEvenMoments4 (lam : ℕ → ℝ) : Prop where
  m2 : Tendsto (primeAvg fun p => lam p ^ 2) atTop (nhds 1)
  m4 : Tendsto (primeAvg fun p => lam p ^ 4) atTop (nhds 2)
  m6 : Tendsto (primeAvg fun p => lam p ^ 6) atTop (nhds 5)
  m8 : Tendsto (primeAvg fun p => lam p ^ 8) atTop (nhds 14)

structure ClassicalSL2ZHeckeMaass (lam : ℂ) (f : ℍ → ℂ) (ev : ℕ → ℝ) : Prop where
  cuspForm : MaassForm.IsMaassCuspFormGamma0 1 (1 : DirichletCharacter ℂ 1) lam f
  heckeEig : ∀ (p : ℕ) (hp : p.Prime) (z : ℍ),
    MaassForm.hecke (1 : DirichletCharacter ℂ 1) p hp.pos f z = (ev p : ℂ) * f z

theorem uncond_density_lb_deg1 {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam) {r : ℝ} (hr : 1 < r) :
    1 - 1 / r ^ 2 ≤ liminf (smallEigenvalueRatio lam r) atTop := sorry

theorem uncond_density_lb_deg3 {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam)
    {r : ℝ} (hr0 : 0 < r) (hr2 : r ^ 2 < 2) :
    (-(r ^ 2) ^ 2 + 3 * r ^ 2 - 1) / (r ^ 2 * (5 - 2 * r ^ 2)) ≤
      liminf (smallEigenvalueRatio lam r) atTop := sorry

theorem uncond_density_lb_at_one {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam) :
    (1 / 3 : ℝ) ≤ liminf (smallEigenvalueRatio lam 1) atTop := sorry

theorem ramanujan_density_lb_regimeA {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam)
    (hRam : ∀ p : ℕ, p.Prime → |lam p| ≤ 2)
    {r : ℝ} (hr0 : 0 < r) (hr2 : r ^ 2 < 3 / 2) :
    (-5 * (r ^ 2) ^ 2 + 12 * r ^ 2 - 3) / (12 * r ^ 2 * (2 - r ^ 2)) ≤
      liminf (smallEigenvalueRatio lam r) atTop := sorry

theorem ramanujan_strictly_improves_uncond {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (-(r ^ 2) ^ 2 + 3 * r ^ 2 - 1) / (r ^ 2 * (5 - 2 * r ^ 2)) <
      (-5 * (r ^ 2) ^ 2 + 12 * r ^ 2 - 3) / (12 * r ^ 2 * (2 - r ^ 2)) := sorry

theorem ramanujan_density_lb_at_three_fifths {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam)
    (hRam : ∀ p : ℕ, p.Prime → |lam p| ≤ 2) :
    (35 / 369 : ℝ) ≤ liminf (smallEigenvalueRatio lam (3 / 5)) atTop := sorry

theorem ramanujan_density_lb_regimeB {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam)
    (hRam : ∀ p : ℕ, p.Prime → |lam p| ≤ 2)
    {r : ℝ} (hr0 : 0 < r) (hr_lo : 2 < r ^ 2) (hr_hi : r ^ 2 < 4) :
    1 - 3 / (r ^ 2 * (2 * (r ^ 2) ^ 2 - 6 * r ^ 2 + 6) * (4 - r ^ 2)) -
      (r ^ 2 - 1) * (3 - r ^ 2) / (4 * (5 * r ^ 2 - 6) * (4 - r ^ 2)) ≤
      liminf (smallEigenvalueRatio lam r) atTop := sorry

theorem ramanujan_density_lb_at_sqrt_three {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam)
    (hRam : ∀ p : ℕ, p.Prime → |lam p| ≤ 2) :
    (5 / 6 : ℝ) ≤ liminf (smallEigenvalueRatio lam (Real.sqrt 3)) atTop := sorry

theorem uncond_small_eigenvalue_ub {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    limsup (smallEigenvalueRatioLe lam r) atTop ≤ 3 / ((1 - r ^ 2) ^ 2 * (3 - r ^ 2) ^ 2) := sorry

theorem uncond_zero_eigenvalue_ub {lam : ℕ → ℝ} (hM : HasEvenMoments4 lam) :
    limsup (smallEigenvalueRatioLe lam 0) atTop ≤ (1 / 3 : ℝ) := sorry

theorem sl2z_maass_small_hecke_density_regimeA (hRam : MaassForm.Ramanujan)
    {lam : ℂ} {f : ℍ → ℂ} {ev : ℕ → ℝ}
    (hf : ClassicalSL2ZHeckeMaass lam f ev) (hM : HasEvenMoments4 ev)
    {r : ℝ} (hr0 : 0 < r) (hr2 : r ^ 2 < 3 / 2) :
    (-5 * (r ^ 2) ^ 2 + 12 * r ^ 2 - 3) / (12 * r ^ 2 * (2 - r ^ 2)) ≤
      liminf (smallEigenvalueRatio ev r) atTop := sorry

theorem sl2z_maass_small_hecke_density_three_fifths (hRam : MaassForm.Ramanujan)
    {lam : ℂ} {f : ℍ → ℂ} {ev : ℕ → ℝ}
    (hf : ClassicalSL2ZHeckeMaass lam f ev) (hM : HasEvenMoments4 ev) :
    (35 / 369 : ℝ) ≤ liminf (smallEigenvalueRatio ev (3 / 5)) atTop := sorry

theorem sl2z_maass_small_hecke_density_regimeB (hRam : MaassForm.Ramanujan)
    {lam : ℂ} {f : ℍ → ℂ} {ev : ℕ → ℝ}
    (hf : ClassicalSL2ZHeckeMaass lam f ev) (hM : HasEvenMoments4 ev)
    {r : ℝ} (hr0 : 0 < r) (hr_lo : 2 < r ^ 2) (hr_hi : r ^ 2 < 4) :
    1 - 3 / (r ^ 2 * (2 * (r ^ 2) ^ 2 - 6 * r ^ 2 + 6) * (4 - r ^ 2)) -
      (r ^ 2 - 1) * (3 - r ^ 2) / (4 * (5 * r ^ 2 - 6) * (4 - r ^ 2)) ≤
      liminf (smallEigenvalueRatio ev r) atTop := sorry

theorem sl2z_maass_small_hecke_density_sqrt_three (hRam : MaassForm.Ramanujan)
    {lam : ℂ} {f : ℍ → ℂ} {ev : ℕ → ℝ}
    (hf : ClassicalSL2ZHeckeMaass lam f ev) (hM : HasEvenMoments4 ev) :
    (5 / 6 : ℝ) ≤ liminf (smallEigenvalueRatio ev (Real.sqrt 3)) atTop := sorry

theorem selberg_eigenvalue_ge_quarter (hSel : MaassForm.Selberg)
    (Γ : Subgroup SL(2, ℤ)) (hΓ : IsCongruenceSubgroup Γ)
    (lam : ℂ) (f : ℍ → ℂ) (hf : MaassForm.IsMaass Γ lam f) :
    ∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x := sorry

theorem selberg_gamma0_ge_quarter (hSel : MaassForm.Selberg)
    (N : ℕ) (hN : N ≠ 0) (lam : ℂ) (f : ℍ → ℂ)
    (hf : MaassForm.IsMaass (Gamma0 N) lam f) :
    ∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x := sorry

theorem selberg_gamma1_ge_quarter (hSel : MaassForm.Selberg)
    (N : ℕ) (hN : N ≠ 0) (lam : ℂ) (f : ℍ → ℂ)
    (hf : MaassForm.IsMaass (Gamma1 N) lam f) :
    ∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x := sorry

theorem selberg_maass_cusp_form_gamma0_ge_quarter (hSel : MaassForm.Selberg)
    (N : ℕ) (hN : N ≠ 0) (χ : DirichletCharacter ℂ N) (lam : ℂ) (f : ℍ → ℂ)
    (hf : MaassForm.IsMaassCuspFormGamma0 N χ lam f) :
    ∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x := sorry

end MaassDensity
