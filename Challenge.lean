/-
Copyright 2026 Liuning Peng. Apache-2.0, see LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Challenge Statements: Density of Small Hecke Eigenvalues of Maass Cusp Forms
# (`arXiv:2612.36483v1`) & Classical Congruence-Subgroup Selberg Spectral Gap

100% standalone pure-Mathlib (`v4.35.0`) challenge file. The definitions in
`namespace MaassForm` reproduce `constantterm/gln@9924a353b`
(`Functoriality/SmallRank/Statements/MaassForms/Classical.lean`) verbatim.
-/

@[expose] public section

open Filter Topology UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ContDiff

noncomputable section

namespace MaassForm

def dd (u : ℂ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  deriv (fun t : ℝ => f (ofComplex (z + t * u))) 0

def hyperbolicLaplacian (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  -(z.im : ℂ) ^ 2 * (dd 1 (dd 1 f) z + dd Complex.I (dd Complex.I f) z)

structure IsMaass (Γ : Subgroup SL(2, ℤ)) (lam : ℂ) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z | 0 < z.im}
  inv : ∀ γ ∈ Γ, ∀ z, f (γ • z) = f z
  eig : ∀ z, hyperbolicLaplacian f z = lam * f z
  bdd : ∃ C, ∀ z, ‖f z‖ ≤ C
  cusp : ∀ (g : SL(2, ℤ)) (h : ℕ), 0 < h → g * ModularGroup.T ^ h * g⁻¹ ∈ Γ →
    ∀ z, ∫ x in (0 : ℝ)..h, f (g • (x +ᵥ z)) = 0
  ne : f ≠ 0

def aff (a : ℝ) (ha : 0 < a) (b : ℝ) (z : ℍ) : ℍ :=
  ⟨a * z + b, by simpa using mul_pos ha z.im_pos⟩

def hecke {N : ℕ} (χ : DirichletCharacter ℂ N) (p : ℕ) (hp : 0 < p) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (Real.sqrt p : ℂ)⁻¹ * (χ p * f (aff p (by positivity) 0 z) +
    ∑ b : Fin p, f (aff (p : ℝ)⁻¹ (by positivity) ((b : ℕ) / p) z))

structure IsMaassCuspFormGamma0 (N : ℕ) (χ : DirichletCharacter ℂ N) (lam : ℂ) (f : ℍ → ℂ) : Prop
    extends IsMaass (Gamma1 N) lam f where
  neb : ∀ γ ∈ Gamma0 N, ∀ z, f (γ • z) = χ (γ 1 1 : ℤ) * f z

def Selberg : Prop := ∀ (Γ : Subgroup SL(2, ℤ)) (lam : ℂ) (f : ℍ → ℂ),
  IsCongruenceSubgroup Γ → IsMaass Γ lam f → ∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x

def Ramanujan : Prop := ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (lam : ℂ) (f : ℍ → ℂ) (p : ℕ)
  (hp : p.Prime) (a : ℂ), N ≠ 0 → ¬ p ∣ N → IsMaassCuspFormGamma0 N χ lam f →
  (∀ z, hecke χ p hp.pos f z = a * f z) → ‖a‖ ≤ 2

end MaassForm

namespace MaassDensity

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
end
