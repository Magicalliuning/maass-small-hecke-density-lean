# Density of Small Hecke Eigenvalues of Maass Cusp Forms (`arXiv:2612.36483v1`) — Lean 4

Machine-checked Lean 4 (`v4.35.0`, pure Mathlib, Palomar-ready `module` build) formalization of the polynomial minorant/majorant moment method for small prime-indexed Hecke eigenvalues $|\lambda_f(p)| < r$ of weight-zero Hecke–Maass cusp forms for $\mathrm{SL}_2(\mathbb{Z})$ (Kumari–Sali–Walji, `arXiv:2612.36483v1`), together with sharp Ramanujan-improved degree-4 lower bounds and the classical congruence-subgroup Selberg spectral gap $\lambda_1 \ge 1/4$, using verbatim `MaassForm` definitions from [`constantterm/gln`](https://github.com/constantterm/gln) (commit `9924a353b78b2920c20fdf585ae0e302d6206451`, MIT-verified 5/8 including Lean paranoid kernel).

## Main Formalized Theorems

1. **Pure-Mathlib Moment-Method Core (`MaassDensity/MomentMethod.lean`)** — zero external dependencies beyond Mathlib `v4.34.1`:
   - `density_lb_of_minorant`, `liminf_density_lb_of_minorant`, `density_ub_of_majorant`, `limsup_density_ub_of_majorant`: general degree-$\le 4$ polynomial minorant/majorant density transfer principles under the known even Catalan moments `HasEvenMoments4` ($M_2 = 1, M_4 = 2, M_6 = 5, M_8 = 14$).
   - `uncond_density_lb_deg1`: Ramakrishnan degree-1 lower bound $\liminf d(|\lambda(p)| < r) \ge 1 - 1/r^2$ ($r > 1$).
   - `uncond_density_lb_deg3` & `uncond_density_lb_at_one`: Kumari–Sali–Walji (`arXiv:2612.36483v1` Theorem 1.1) degree-3 lower bound
     $$\liminf d(|\lambda(p)| < r) \ge \frac{-r^4 + 3r^2 - 1}{r^2(5 - 2r^2)} \quad (0 < r < \sqrt{2}),$$
     strictly positive above $r_1 = (\sqrt{5} - 1)/2 \approx 0.618034$, giving $\ge 1/3$ at $r = 1$.
   - `ramanujan_density_lb_regimeA`, `ramanujan_strictly_improves_uncond`, `ramanujan_density_lb_at_three_fifths`: under $|\lambda(p)| \le 2$, the degree-4 minorant $(r^2 - t)(4 - t)(t - a)^2 / (4 r^2 a^2)$ at $a = 3(2 - r^2)/(3 - 2 r^2)$ proves
     $$\liminf d(|\lambda(p)| < r) \ge \frac{-5r^4 + 12r^2 - 3}{12 r^2(2 - r^2)} \quad (0 < r^2 < 3/2),$$
     lowering the positivity threshold to $r_{\mathrm{Ram}} = \sqrt{(6 - \sqrt{21})/5} \approx 0.532433$, strictly beating the unconditional degree-3 bound on the entire sub-unit regime $0 < r < 1$ by $(1 - r^2)(3 - r^2)(3 - 2r^2) / (12 r^2 (2 - r^2)(5 - 2r^2)) > 0$, and giving $\ge 35/369 \approx 9.485\%$ at $r = 3/5$.
   - `ramanujan_density_lb_regimeB` & `ramanujan_density_lb_at_sqrt_three`: sharp Markov–Krein degree-4 lower bound for $2 < r^2 < 4$, yielding $\ge 5/6 \approx 83.33\%$ at $r = \sqrt{3}$ (improving Ramakrishnan's $2/3$ by $+1/6$).
   - `uncond_small_eigenvalue_ub` & `uncond_zero_eigenvalue_ub`: unconditional upper bounds $\limsup d(|\lambda(p)| \le r) \le 3 / ((1 - r^2)^2 (3 - r^2)^2)$ ($0 \le r < 1$) and $\limsup d(\lambda(p) = 0) \le 1/3$.

2. **Classical Maass Cusp Form & Selberg Bridge (`MaassDensity/ClassicalStatements.lean` & `MaassDensity/ClassicalBridge.lean`)** — 100% pure Mathlib `v4.35.0` reproducing the verbatim `MaassForm` interface from `constantterm/gln@9924a353b` (`Functoriality/SmallRank/Statements/MaassForms/Classical.lean`, see [`NOTICE`](NOTICE)):
   - `ramanujan_bound_sl2z`, `sl2z_maass_small_hecke_density_regimeA`, `sl2z_maass_small_hecke_density_three_fifths`, `sl2z_maass_small_hecke_density_regimeB`, `sl2z_maass_small_hecke_density_sqrt_three`.
   - `selberg_eigenvalue_ge_quarter`, `selberg_gamma0_ge_quarter`, `selberg_gamma1_ge_quarter`, `selberg_maass_cusp_form_gamma0_ge_quarter`.

3. **Optional Upstream Closure (`interop/Closed.lean`)**:
   - Discharges `MaassForm.Selberg` and `MaassForm.Ramanujan` unconditionally via `AutomorphicTensorProduct.selberg_and_ramanujan_maass` from `constantterm/gln@9924a353b` (`Functoriality.SmallRank.Assembly.TensorProduct.Main`).

## Verification Scope (Honest Distinction)

- **Locally kernel-checked by Lean `4.35.0` (100% pure Mathlib, zero external repo dependency)**:
  - `MaassDensity/ClassicalStatements.lean`, `MaassDensity/MomentMethod.lean` (14 theorems), `MaassDensity/ClassicalBridge.lean` (9 theorems), `MaassDensity.lean`, `Challenge.lean`, `Solution.lean`, and `scripts/CheckAxioms.lean` (all 18 Palomar comparator targets: `0 sorry`, `0 admit`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Upstream closure (`interop/Closed.lean`)**: references `AutomorphicTensorProduct.selberg_and_ramanujan_maass` from `constantterm/gln@9924a353b` (independently audited by MIT at `~drew/gln/`, 5/8 checks passing including Lean's paranoid kernel; not rebuilt from scratch locally).
- **Analytic moment input**: the classical even moment asymptotics $M_2 = 1, M_4 = 2, M_6 = 5, M_8 = 14$ (Rankin–Selberg + Kim–Shahidi / Kim $\operatorname{Sym}^m$, $m \le 4$) are stated explicitly via `HasEvenMoments4`.

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).
