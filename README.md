# Bose–Einstein Condensation and Sharp Plasmon Response in the High-Density Three-Dimensional Coulomb Bose Gas

This standalone Lean 4.36.0 formalization accompanies the paper *Bose–Einstein
Condensation and Sharp Plasmon Response in the High-Density Three-Dimensional
Coulomb Bose Gas*. In the three-dimensional Coulomb Bose gas (one-component
bosonic jellium) at high density, Foldy's Bogoliubov theory predicts a
ground-state correlation energy per particle scaling as $r_s^{-3/4}$ in the
Wigner–Seitz radius $r_s$, macroscopic Bose–Einstein condensation (BEC) with
leading depletion $1 - q_0 \sim c_{\mathrm{at}}\thinspace r_s^{3/4}$
($c_{\mathrm{at}} \approx 0.2114$), and a gapped collective plasmon excitation
branch replacing the acoustic phonon cone. Working directly with genuine
$1/(4\pi r)$ Coulomb singularities in a uniform neutralizing background on
periodic cubes of arbitrary side $\ell \ge 1$ with no ultraviolet or occupation
cutoff, we prove uniform BEC ($1 - q_0 = O(1/d)$ for all $\ell \ge 1$ above a
single threshold in plasma density $d = N/\ell^3 \propto r_s^{-3/4}$),
convergence of $(1 - q_0)/r_s^{3/4}$ to Foldy's exact constant
$c_{\mathrm{at}} = \sqrt{2}\thinspace \Gamma(1/4)^2 / (12 \cdot 3^{1/4}\pi^{3/2}) \approx 0.211393$
(equivalently $`d(1 - q_0) \to c_{\mathrm{dep}} = \Gamma(1/4)^2 / (96 \pi^{5/2})`$)
as $\ell \to \infty$ and $r_s \downarrow 0$ at arbitrary relative rates,
$(1 + \lVert p \rVert^2)$-weighted $\ell^1$ convergence per unit volume of the
nonzero-momentum occupations to the Bogoliubov profile, and volume-uniform
concentration of the $f$-sum-weighted longitudinal density response $\nu_p$ on
the gapped plasmon–Bogoliubov dispersion
$e_p = \sqrt{1 + \lVert p \rVert^4}$ across all nonzero wave vectors. The
formalization also establishes ground-state existence, simplicity, and $H^2$
regularity for every finite box, the position-space point-charge eigen-equation
almost everywhere, uniform $k$-particle marginal bounds, exponential local
particle-number and electrostatic-potential oscillation estimates, a fixed-box
short-time point-potential product formula, and exponential bounds on
simultaneous shortages of confined point-potential trajectories.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Theorem index](docs/Theorems.md) · [Proof guide](docs/Proof.md) ·
[Verification](docs/Verification.md) · [Metadata](formalization.yaml) ·
[Citation](CITATION.cff)

## Model and normalizations

A canonical box [`Box`](Challenge.lean#L34) specifies an integer particle
number $N \ge 1$ and side length $\ell > 0$, with volume $V = \ell^3$ and
density $d = N / V$ (so $N = d V$ identically). Working in plasma units where
the single-particle kinetic operator is $-\Delta$, reciprocal wave vectors are
indexed by $k \in \mathbb{Z}^3$ (`Wave`) with physical momentum
$p = (2\pi / \ell) k$, kinetic energy $t_p = \lVert p \rVert^2$
(`energy ℓ k`), and Bogoliubov–plasmon dispersion
$e_p = \sqrt{1 + t_p^2} = \sqrt{1 + \lVert p \rVert^4}$ (`peak ℓ p`). A
configuration $x \in (\mathbb{Z}^3)^N$ (`Config N`) lists $N$ labelled momenta;
complex bosonic states $u : (\mathbb{Z}^3)^N \to \mathbb{C}$ (`State N`) are
invariant under all particle-label permutations (`Boson`) and belong to the
periodic $H^1$ form domain (`Domain`) without any ultraviolet or local
occupation cutoff.

The neutralized periodic Coulomb Green multiplier is $g_p = 1 / t_p$ for
$p \ne 0$ and $g_0 = 0$ (enforced by Lean's $1/0 = 0$ and verified by the
discrete Poisson identity [`green_poisson`](Challenge.lean#L424)
$t_p g_p = 1 - \delta_{p, 0}$). On real amplitudes $\psi$, the canonical
quadratic form is

$$
\mathcal{E}_\ell(\psi)
  = \sum_x \left(\sum_{i=1}^N t_{x_i}\right) \psi(x)^2
    + \frac{1}{4N} \sum_{p \ne 0} \frac{1}{t_p}
      \sum_{i \ne j} \sum_x \psi(x)\thinspace \psi(x + p e_i - p e_j),
$$

with complex form $`\mathcal{E}_\ell^{\mathbb{C}}(u) = \mathcal{E}_\ell(\mathrm{Re}\thinspace u) + \mathcal{E}_\ell(\mathrm{Im}\thinspace u)`$
(`complexForm`) over the full permutation-symmetric $H^1$ domain
(`Admissible`). Because $1/(4N) = \frac{1}{2} \cdot \frac{1}{2d} \cdot \frac{1}{V}$,
the interaction corresponds in position space on $(\mathbb{T}^3)^N$ to the
neutralized pair potential

$$
W_\ell(X) = \frac{1}{4d} \sum_{i=1}^N \sum_{j \ne i} G_\ell(X_i - X_j),
$$

where the mean-zero periodic Green function $G_\ell \in L^2(\mathbb{T}^3)$ has
Fourier coefficients $g_q / V$ and satisfies
$G_\ell(z) = (4\pi r)^{-1} + H_\ell(z)$ for $0 < r \le \ell / 8$ with
$H_\ell$ continuous ([`canonical_point_equation`](Challenge.lean#L795); at the
Haar-null point $z = 0$, Lean's $1/0 = 0$ yields $`G_\ell(0) = H_\ell(0)`$).
The Fourier identity [`coulomb_identity`](Challenge.lean#L432) rewrites the
interaction in terms of the static structure factor
$S(p) = \lVert \rho_p \psi \rVert^2 / N$ as
$\frac{1}{4} \sum_{p \ne 0} (S(p) - 1) / t_p$, and
[`point_heat_limit`](Challenge.lean#L428) recovers the unregularized point
interaction from heat smearing $e^{-s t_p} g_p$ as $s \downarrow 0$.

For any canonical complex ground state $u$, let $N_p$ be the mean occupation of
mode $p$, $q_0 = N_0 / N$ (`complexQ`) the condensate fraction, and

$$
h_p = \frac{(e_p - t_p)^2}{4 t_p e_p}
  = \frac{1}{2}\left(\frac{t_p + 1/(2 t_p)}{e_p} - 1\right) \qquad (p \ne 0),
\qquad h_0 = 0
$$

the discrete Bogoliubov occupation profile (`reference ℓ k`, equated with the
standard formula away from $p = 0$ in [`bog_eq`](Challenge.lean#L398)), with
finite-box reference density $B(\ell) = V^{-1} \sum_{p \ne 0} h_p$
(`boxSum ℓ`). For any complete orthonormal family $S$ of real symmetric
variational eigenvectors (`Complete b S`) and any nonzero wave vector $p \ne 0$,
the per-particle density spectral measure (`complexResponse b u p S`) assigns
weight $\lvert \langle g, \rho_p u \rangle \rvert^2 / N$ to each excitation gap
$\omega = E_g - E_0$, and the energy-weighted $f$-sum measure is
$d\nu_p(\omega) = (\omega / t_p)\thinspace d\mu_p(\omega)$
(`fSum (energy b.side p) (complexResponse b u p S)`).

## Main results

**1. Canonical ground states, point-charge equation, and one-sided $f$-sum.**
For every box ($\ell > 0$, $N \ge 1$), there exists a canonical real and
complex ground state ([`ground_exists`](Challenge.lean#L437),
[`complex_ground_exists`](Challenge.lean#L439)), every symmetric variational
eigenvector lies in $H^2$ ([`Eigen.regular`](Challenge.lean#L456)), the ground
energy is the minimum over the full unsymmetrized labelled $H^1$ domain
([`Ground.bottom`](Challenge.lean#L554)), and the ground state is unique up to
a global constant phase ([`Ground.only_sign`](Challenge.lean#L563),
[`ComplexGround.phase`](Challenge.lean#L575)), has even momentum parity,
nonzero vacuum amplitude, and zero total momentum
([`Ground.even`](Challenge.lean#L559), [`Ground.vacuum`](Challenge.lean#L561),
[`Ground.rest`](Challenge.lean#L568)). Every canonical complex ground state
satisfies the position-space Schrödinger equation
$(-\Delta + W_\ell) F = E_0 F$ almost everywhere on $(\mathbb{T}^3)^N$
([`canonical_point_equation`](Challenge.lean#L795)). For every $p \ne 0$, the
density response measure is independent of the choice of ground state and
complete real eigenbasis
([`complex_response_invariant`](Challenge.lean#L583)), has zero mass on
$(-\infty, 0]$ (no negative excitations and no elastic peak), satisfies the
exact $f$-sum rule $\int \omega\thinspace d\mu_p(\omega) = t_p$, and makes
$\nu_p$ a Borel probability measure ([`one_sided_fsum`](Challenge.lean#L587)).

**2. All-box uniform BEC and exact Bogoliubov depletion.**
Set $c_{\mathrm{dep}} = \Gamma(1/4)^2 / (96 \pi^{5/2}) \approx 0.0078273767$.
There is a single density threshold $D \ge 1$ such that simultaneously for
**every** side length $\ell \ge 1$ (with no upper constraint on $\ell$),
$d \ge D$, and every canonical complex ground state $u$,

$$
0 \le 1 - q_0 \le \frac{972 c_{\mathrm{dep}} + 1}{d}
$$

([`uniform_bec`](Challenge.lean#L953)), yielding $q_0 \to 1$ as $d \to \infty$
uniformly in $\ell \ge 1$ ([`high_density_bec`](Challenge.lean#L958)).
Moreover, for every $\varepsilon > 0$ there is a single threshold $D(\varepsilon) \ge 1$
such that for all $\ell \ge 1$ and $d \ge D(\varepsilon)$,

$$
\left\lvert d(1 - q_0) - B(\ell) \right\rvert < \varepsilon,
\qquad
\frac{1}{V} \sum_{p \ne 0} (1 + \lVert p \rVert^2) \lvert N_p - h_p \rvert < \varepsilon
$$

([`uniform_depletion`](Challenge.lean#L948),
[`all_box_errors`](Challenge.lean#L937)). Since
$B(\ell) \to c_{\mathrm{dep}}$ as $\ell \to \infty$
([`boxSum_limit`](Challenge.lean#L404)), taking $\ell \to \infty$ and
$d \to \infty$ at **arbitrary** relative rates yields

$$
\lim_{\ell \to \infty,\ d \to \infty} d (1 - q_0)
  = \frac{\Gamma(1/4)^2}{96 \pi^{5/2}}
$$

([`depletion_coefficient`](Challenge.lean#L943)). In atomic units with particle
density $\rho$, plasma wave number $k_{\mathrm{pl}} = (16\pi \rho)^{1/4}$,
$d = k_{\mathrm{pl}} / (16\pi)$, and Wigner–Seitz radius $r_s$ defined by
$\frac{4\pi}{3} \rho r_s^3 = 1$, letting $r_s \downarrow 0$ and $\ell \to \infty$
at arbitrary relative rates gives

$$
\lim_{\ell \to \infty,\ r_s \downarrow 0} \frac{1 - q_0}{r_s^{3/4}}
  = (16\pi)^{3/4} \left(\frac{4\pi}{3}\right)^{1/4}
    \frac{\Gamma(1/4)^2}{96 \pi^{5/2}}
  \approx 0.2113930862
$$

([`atomic_conversion`](Challenge.lean#L414),
[`atomic_depletion`](Challenge.lean#L963); the 24-digit rational enclosure in
[`docs/constants.out`](docs/constants.out) is an independent numerical
cross-check). For arbitrary bounded physical displacements $y_i$
($\lVert y_i \rVert \le L$), the scaled local one-body difference
$V^{-1} \sum_p (1 - \cos(y_i \cdot p))(N_p - h_p)$ also converges to $0$ as
$d \to \infty$ uniformly in $\ell \ge 1$ ([`local_one_body`](Challenge.lean#L721)).

**3. Plasmon–Bogoliubov concentration of the longitudinal density response.**
There is an absolute constant $C > 0$ such that for **every** $\ell \ge 1$,
$d \ge 1$, canonical complex ground state $u$, complete real eigenbasis $S$,
and **every** nonzero reciprocal wave vector $p \ne 0$,

$$
\frac{1}{e_p^2} \int_{\mathbb{R}} (\omega - e_p)^2\thinspace d\nu_p(\omega)
  \le \frac{C \lVert p \rVert^2}{d^{2/7} \max(1, \lVert p \rVert)^3}
$$

([`longitudinal_rate`](Challenge.lean#L972)). Consequently, for every
$\varepsilon > 0$ there is a single threshold $D(\varepsilon) \ge 1$ such that
the relative second moment is below $\varepsilon$ and the $f$-sum probability
outside any relative window $\lvert \omega - e_p \rvert \ge \delta e_p$ is
below $\varepsilon / \delta^2$, uniformly over all boxes $\ell \ge 1$ and all
nonzero modes $p \ne 0$ ([`relative_concentration`](Challenge.lean#L979)). On
any bounded momentum band $0 < \lVert p \rVert^2 \le M$ (including lowest-shell
modes $\lVert p \rVert \to 0$ as $\ell \to \infty$), the absolute mean-square
spread $\int (\omega - e_p)^2\thinspace d\nu_p(\omega)$ converges uniformly to
$0$ as $d \to \infty$ ([`longitudinal_concentration`](Challenge.lean#L817),
[`longitudinal_limit`](Challenge.lean#L828)). The spectral measure allows dark
eigenstates with zero density matrix element; neither a bulk spectral gap for
all excitations at fixed density nor the sharper $O(\lVert p \rVert^2 / d)$
spread rate is claimed.

**4. Foldy energetics, position-space statistics, point-field oscillations, and confined paths.**
Across all $\ell \ge 1$ and $d \ge 1$, the ground-state energy obeys matching
volume-uniform discrete Foldy lower and upper bounds
([`foldy_lower`](Challenge.lean#L486), [`foldy_upper`](Challenge.lean#L489)),
and the momentum-averaged weighted spread satisfies
$V^{-1} \sum_{p \ne 0} e_p^{-3} \int (\omega - e_p)^2\thinspace d\nu_p \le C \sqrt{(1 + \log d)/d}$
([`spread_rate`](Challenge.lean#L496)). In position space, every $k$-particle
marginal has density bounded by $C(k)$ relative to probability Haar measure
([`uniform_marginal`](Challenge.lean#L743)), local ball counts and arbitrary
grid-subset sums obey exponential upper tails $2^{-(2n+4)}$
([`uniform_crowding`](Challenge.lean#L749),
[`simultaneous_crowding`](Challenge.lean#L757),
[`local_square_form`](Challenge.lean#L764)), and short-range Coulomb annulus
and velocity-weighted sums obey volume-uniform second-moment bounds
([`uniform_annulus`](Challenge.lean#L772),
[`uniform_velocity`](Challenge.lean#L807)). For an absolute radius $R \ge 40$
and separated balls of radius $R$ ($\ell > 2R$, $d \ge 1$), an explicit
variational floor holds throughout the labelled complex $H^1$ domain and gives
the joint exponential shortage bound $\exp(-2 c d k)$
([`uniform_shortage`](Challenge.lean#L838)). For separated centres obeying a
quadratic growth bound with parameter $L \ge 1$, simultaneous large local $L^2$
oscillations of the point-charge field (modulo constants) have probability at
most $\exp(-c d k)$ ([`uniform_field`](Challenge.lean#L861)). Finally, for
$\ell > 2$, alternating free heat steps and multiplication by
$e^{s(E_0 - W_\ell)}$ converges in $L^2$ to the ground state uniformly for
$n s \le T$ as $s \downarrow 0$ ([`canonical_product`](Challenge.lean#L880)),
and on fine dyadic time meshes the point-potential path weights have mass
tending to $1$ with simultaneous shortages of confined trajectories bounded by
$\exp(-c d k)$ ([`uniform_confined`](Challenge.lean#L913)).

## Overview of the 90 verified theorems

All 90 comparison targets listed in [`comparator.json`](comparator.json) are
closed theorems in the `CoulombBEC` namespace, specified independently in
[`Challenge.lean`](Challenge.lean) and proved from first principles in
[`Solution.lean`](Solution.lean) (which never imports `Challenge.lean`). See
[`docs/Theorems.md`](docs/Theorems.md) for the complete 90-entry line-anchored
index.

| Theme | Count | Representative entry points in `Challenge.lean` |
| --- | ---: | --- |
| Reference Bogoliubov profile, continuum limit, and atomic units | 8 | [`infrared_depletion`](Challenge.lean#L386), [`bog_eq`](Challenge.lean#L398), [`boxSum_limit`](Challenge.lean#L404), [`band_error`](Challenge.lean#L406), [`atomic_conversion`](Challenge.lean#L414), [`slab_detection`](Challenge.lean#L418) |
| Canonical model, ground-state existence, simplicity, and $f$-sum | 22 | [`green_poisson`](Challenge.lean#L424), [`coulomb_identity`](Challenge.lean#L432), [`ground_exists`](Challenge.lean#L437), [`Eigen.regular`](Challenge.lean#L456), [`Ground.only_sign`](Challenge.lean#L563), [`Ground.rest`](Challenge.lean#L568), [`ComplexGround.phase`](Challenge.lean#L575), [`one_sided_fsum`](Challenge.lean#L587) |
| Foldy bounds, averaged spread, and finite-box / one-sided depletion | 21 | [`deviation_bound`](Challenge.lean#L471), [`foldy_lower`](Challenge.lean#L486), [`foldy_upper`](Challenge.lean#L489), [`spread_rate`](Challenge.lean#L496), [`finite_depletion`](Challenge.lean#L531), [`lower_all_boxes`](Challenge.lean#L696), [`local_one_body`](Challenge.lean#L721) |
| Hessian, contact deficit, electric field, and force residuals | 16 | [`hessian_formula`](Challenge.lean#L623), [`uniform_hessian`](Challenge.lean#L641), [`contact_deficit`](Challenge.lean#L645), [`Ground.electric`](Challenge.lean#L662), [`Ground.acceleration_line`](Challenge.lean#L668), [`spread_residual`](Challenge.lean#L685), [`collision_bound`](Challenge.lean#L732), [`physical_residual`](Challenge.lean#L783) |
| Position-space law, point equation, crowding, shortage, field, and paths | 13 | [`canonical_position`](Challenge.lean#L740), [`uniform_marginal`](Challenge.lean#L743), [`uniform_crowding`](Challenge.lean#L749), [`simultaneous_crowding`](Challenge.lean#L757), [`uniform_annulus`](Challenge.lean#L772), [`canonical_point_equation`](Challenge.lean#L795), [`uniform_velocity`](Challenge.lean#L807), [`uniform_shortage`](Challenge.lean#L838), [`tight_depletion`](Challenge.lean#L852), [`uniform_field`](Challenge.lean#L861), [`canonical_product`](Challenge.lean#L880), [`uniform_confined`](Challenge.lean#L913) |
| All-box BEC, exact depletion limits, and all-mode plasmon concentration | 10 | [`longitudinal_concentration`](Challenge.lean#L817), [`longitudinal_limit`](Challenge.lean#L828), [`all_box_errors`](Challenge.lean#L937), [`depletion_coefficient`](Challenge.lean#L943), [`uniform_depletion`](Challenge.lean#L948), [`uniform_bec`](Challenge.lean#L953), [`high_density_bec`](Challenge.lean#L958), [`atomic_depletion`](Challenge.lean#L963), [`longitudinal_rate`](Challenge.lean#L972), [`relative_concentration`](Challenge.lean#L979) |

## Proof architecture

The proof is organized in [`CoulombBEC/`](CoulombBEC/) into 1,373 Lean `module`
files (all reachable from [`Solution.lean`](Solution.lean), with zero unused
files):

1. **Canonical spectral foundations and Foldy bounds.** Direct variational
   minimization establishes ground-state existence, completeness of a real
   symmetric eigenbasis, $H^2$ regularity, simplicity via a position-space
   logarithmic inequality, and zero total momentum. Coupling-rescaled finite
   differences yield the volume-uniform Foldy lower bound, while finite-volume
   paired canonical trial states with a dyadic quartic estimate yield the
   matching Foldy upper bound, uniform static-structure-factor control, and the
   averaged spread bound.
2. **Short-range position statistics and point-charge equation.** Fourier
   correlation bounds produce the $L^2$ position-space wave function, the
   almost-everywhere point-charge eigen-equation, uniform $k$-particle marginal
   densities, exponential crowding bounds on balls and grid subsets, localized
   Hardy velocity-weighted Coulomb bounds, and short-range annulus estimates.
3. **All-mode plasmon concentration.** Exact acceleration identities isolate
   the unsmoothed short-range Coulomb force. Moving antisymmetric vector fields
   cancel the leading singular pair force; combining Hessian, fourth-moment,
   velocity, and crowding estimates yields uniform absolute concentration on
   every bounded band (`longitudinal_concentration`). For unbounded momenta,
   dyadic energy blocks $\kappa^6 \le (\omega + e_p)/e_p \le (2\kappa)^6$ with
   smoothing radii $(16 P v \kappa^2)^{-1}$ ($v = \max(1, \lVert p \rVert)$,
   $P^7 \le d$) pit a spectral factor $\kappa^{-12}$ against a transport cost
   $O(\kappa^{10})$, summing geometrically to `longitudinal_rate`.
4. **Shortages, point-field oscillations, confined paths, and all-box BEC.**
   Conditional particle-move variational trials yield the exponential local
   shortage tail (`uniform_shortage`); third-difference estimates over probe
   nets yield the exponential local point-field oscillation tail
   (`uniform_field`); and heat-step product convergence (`canonical_product`)
   plus twelve-direction dyadic excursion pricing yield the confined-trajectory
   shortage bound (`uniform_confined`). Transferring one particle between
   parallel square arrays via confined trajectories with periodic Lipschitz
   detours (adapting the periodic-detour combinatorics of
   [`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean))
   and Parseval variance bounds on the static structure factor closes the
   uniform infrared window estimate, removing the $\ell^2$ Poincaré factor and
   proving `uniform_bec`, `uniform_depletion`, `depletion_coefficient`, and
   `atomic_depletion`.

See [`docs/Proof.md`](docs/Proof.md) for the detailed stage-by-stage roadmap.

## Repository layout

- [`Challenge.lean`](Challenge.lean) — self-contained Mathlib-only specification of all 167 public model/observable definitions and 90 comparison targets (990 lines, 55,274 bytes).
- [`Solution.lean`](Solution.lean) — public proof entry point exposing all 90 verified theorems in `CoulombBEC`.
- [`CoulombBEC/`](CoulombBEC/) — 1,373 proof and definition modules, all reachable from `Solution.lean`.
- [`Axioms.lean`](Axioms.lean) — axiom audit printing `#print axioms` for all 90 targets.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) — Palomar Registry configuration, v0.4 metadata, citation metadata, and verbatim Apache-2.0 license.
- [`scripts/`](scripts/) — offline metadata/manifest audit (`check.py`), single-pass build and audit runner (`verify.sh`), separate-environment declaration comparison (`check_types.py`), dual-kernel Lake Comparator runner (`compare.sh`), and independent rational constant enclosure (`constants.py`).
- [`docs/`](docs/) — theorem index ([`Theorems.md`](docs/Theorems.md)), proof guide ([`Proof.md`](docs/Proof.md)), verification report ([`Verification.md`](docs/Verification.md)), rational constant output ([`constants.out`](docs/constants.out)), and recorded verification logs ([`docs/verification/`](docs/verification/)).

## Verification and reproduction

This repository pins Lean `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
and Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) via
[`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), and
[`lake-manifest.json`](lake-manifest.json). On a fresh Linux checkout with
unprivileged Bubblewrap support and `CON_RON` pointing to the pinned `con-ron`
binary (Lean `v4.37.0-rc2`, Linux SHA-256
`ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de`), run:

```sh
python3 -B scripts/check.py --manifest
lake exe cache get
VERIFY_JOBS=5 ./scripts/verify.sh
./scripts/compare.sh
```

`scripts/verify.sh` checks metadata, toolchain/package pins, license digest,
`module` headers, and manifest hashes, builds `Solution` and `Challenge` cleanly,
verifies `#print axioms` against [`docs/verification/axioms.log`](docs/verification/axioms.log),
checks full declaration printouts and definition bodies across separate
`Challenge` and `Solution` environments via `scripts/check_types.py`, and
cross-checks the 24-digit rational constant enclosures via `scripts/constants.py`.
`scripts/compare.sh` checks that [`comparator.json`](comparator.json) omits
`external_kernels` and runs `lake comparator` with both `con-ron --jobs=2 --verified`
and Lean's default kernel via a temporary configuration. Full measured Linux
verification logs, Verso rendering records, digests, and `PalomarSubmission`
static contract results are documented in
[`docs/Verification.md`](docs/Verification.md).

## Background references

The following references supply the physical and mathematical-physics context
for the high-density three-dimensional Coulomb Bose gas and longitudinal
density response. No theorem or numerical value from any external work is
assumed in the Lean proofs:

* **L. L. Foldy (1961)**, *Charged Boson Gas*, Phys. Rev. **124**, 649–651
  ([DOI](https://doi.org/10.1103/PhysRev.124.649); Erratum, Phys. Rev. **125**,
  2208 (1962), [DOI](https://doi.org/10.1103/PhysRev.125.2208.3)): original
  Bogoliubov analysis predicting the high-density energy asymptotics, depletion
  law $1 - q_0 \sim c_{\mathrm{at}} r_s^{3/4}$, and gapped plasmon–Bogoliubov
  dispersion.
* **M. Girardeau (1962)**, *Ground State of the Charged Bose Gas*, Phys.
  Rev. **127**, 1809–1818 ([DOI](https://doi.org/10.1103/PhysRev.127.1809)):
  variational pair-correlation study of the high-density charged Bose gas.
* **E. H. Lieb and H. Narnhofer (1975)**, *The Thermodynamic Limit for Jellium*,
  J. Stat. Phys. **12**, 291–310 ([DOI](https://doi.org/10.1007/BF01012066);
  Erratum, J. Stat. Phys. **14**, 465 (1976),
  [DOI](https://doi.org/10.1007/BF01040705)): foundational thermodynamic limit
  for one-component jellium.
* **E. H. Lieb and J. P. Solovej (2001)**, *Ground State Energy of the
  One-Component Charged Bose Gas*, Commun. Math. Phys. **217**, 127–163
  ([DOI](https://doi.org/10.1007/s002200000353); Erratum, Commun. Math. Phys.
  **225**, 219–221 (2002), [DOI](https://doi.org/10.1007/s002201000580)):
  rigorous proof of Foldy's high-density ground-state energy lower bound.
* **E. H. Lieb and J. P. Solovej (2004)**, *Ground State Energy of the
  Two-Component Charged Bose Gas*, Commun. Math. Phys. **252**, 485–534
  ([DOI](https://doi.org/10.1007/s00220-004-1144-1)): rigorous extension of
  Foldy asymptotics to the two-component charged Bose gas.
* **J. P. Solovej (2006)**, *Upper Bounds to the Ground State Energies of the
  One- and Two-Component Charged Bose Gases*, Commun. Math. Phys. **266**,
  797–818 ([DOI](https://doi.org/10.1007/s00220-006-0020-6)): rigorous
  Foldy-matching variational upper bound.
* **E. H. Lieb and R. Seiringer (2010)**, *The Stability of Matter in Quantum
  Mechanics*, Cambridge University Press
  ([DOI](https://doi.org/10.1017/CBO9780511819681)): monograph overview of
  rigorous Coulomb quantum mechanics and charged Bose gases.
* **R. P. Feynman (1954)**, *Atomic Theory of the Two-Fluid Model of Liquid
  Helium*, Phys. Rev. **94**, 262–277
  ([DOI](https://doi.org/10.1103/PhysRev.94.262)): foundational $f$-sum rule
  and Feynman–Bijl relation for collective density excitations.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License, Version 2.0](LICENSE). Under the
author's research direction and specification review, OpenAI Codex designed and
implemented the Lean definitions, proofs, verification scripts, and
documentation. Eleven internal detour and tile modules
([`CoulombBEC/PeriodicDetours.lean`](CoulombBEC/PeriodicDetours.lean) and
`CoulombBEC/Tile*.lean`) adapt periodic-detour and separated-subset combinatorics
from the author's companion Apache-2.0 repository
[`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean/blob/7a1e0cbc6633c42036516b65c4211b0ca1f0aad2/BH/ChoicesOfPaths.lean);
all physical model definitions, analytical estimates, and all 90 comparison
targets are developed independently in this repository. The recorded checks in
[`docs/Verification.md`](docs/Verification.md) constitute a local
self-assessment and do not constitute independent peer review.

Citation metadata is provided in [`CITATION.cff`](CITATION.cff), and
[`formalization.yaml`](formalization.yaml) follows Palomar's v0.4 layout. The
manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight prior to registry submission (which requires the
repository to be public).
