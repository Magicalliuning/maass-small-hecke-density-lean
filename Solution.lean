import MaassDensity

/-!
# Solution Module & Axiom Audit (`B10B`)

Re-exports all 18 declarations matching `Challenge.lean` verbatim and prints
the exact axiom footprint for every target theorem.
-/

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
#print axioms MaassDensity.sl2z_maass_small_hecke_density_regimeA
#print axioms MaassDensity.sl2z_maass_small_hecke_density_three_fifths
#print axioms MaassDensity.sl2z_maass_small_hecke_density_regimeB
#print axioms MaassDensity.sl2z_maass_small_hecke_density_sqrt_three
#print axioms MaassDensity.selberg_eigenvalue_ge_quarter
#print axioms MaassDensity.selberg_gamma0_ge_quarter
#print axioms MaassDensity.selberg_gamma1_ge_quarter
#print axioms MaassDensity.selberg_maass_cusp_form_gamma0_ge_quarter
