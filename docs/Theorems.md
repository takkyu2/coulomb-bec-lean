# Verified Theorem Index

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification](Verification.md)

This index lists all 90 comparison targets specified in
[`Challenge.lean`](../Challenge.lean), verified by
[`comparator.json`](../comparator.json), and proved from first principles in
[`CoulombBEC/`](../CoulombBEC/) (exposed via [`Solution.lean`](../Solution.lean)).
All declaration names live in the `CoulombBEC` namespace.

## 1. Reference Bogoliubov profile, continuum limit, and infrared detection (8 theorems)

| # | Theorem in `Challenge.lean` | Summary | Proof module |
| ---: | --- | --- | --- |
| 1 | [`infrared_depletion`](../Challenge.lean#L386) | Transfers kinetic-weighted occupation differences and low-momentum subset bounds to finite-box depletion error and $(1 + t)$-weighted $\ell^1$ error. | [`Infrared.lean`](../CoulombBEC/Infrared.lean#L51) |
| 2 | [`bog_eq`](../Challenge.lean#L398) | Identifies `bog r` with $\frac{1}{2}((r^2 + 1/(2r^2))/\sqrt{1+r^4} - 1)$ for all $r \ne 0$. | [`Profile.lean`](../CoulombBEC/Profile.lean#L55) |
| 3 | [`reference_weighted_summable`](../Challenge.lean#L401) | Summability of $(1 + t_p) h_p$ on the reciprocal lattice for every $\ell > 0$. | [`Lattice.lean`](../CoulombBEC/Lattice.lean#L83) |
| 4 | [`boxSum_limit`](../Challenge.lean#L404) | Convergence of the discrete reference density $B(\ell) = V^{-1} \sum_{p \ne 0} h_p$ to $c_{\mathrm{dep}} = \Gamma(1/4)^2/(96\pi^{5/2})$ as $\ell \to \infty$. | [`Lattice.lean`](../CoulombBEC/Lattice.lean#L117) |
| 5 | [`band_error`](../Challenge.lean#L406) | Uniform shell truncation bound $\lvert \mathrm{bandSum}(\ell, u, U) - B(\ell) \rvert \le H u + H / U$ for $\ell, u, U > 0$. | [`Shells.lean`](../CoulombBEC/Shells.lean#L127) |
| 6 | [`joint_band_limit`](../Challenge.lean#L409) | Joint convergence of `bandSum` to $c_{\mathrm{dep}}$ as $\ell \to \infty$, $u \downarrow 0$, and $U \to \infty$. | [`Shells.lean`](../CoulombBEC/Shells.lean#L156) |
| 7 | [`atomic_conversion`](../Challenge.lean#L414) | Exact plasma-to-atomic algebraic identity $c_{\mathrm{dep}}/d = (16\pi)^{3/4}(4\pi/3)^{1/4} c_{\mathrm{dep}}\thinspace r_s^{3/4}$. | [`Units.lean`](../CoulombBEC/Units.lean#L60) |
| 8 | [`slab_detection`](../Challenge.lean#L418) | Deterministic three-line slab-translation detection lemma bounding $\sum_{k \in s} f(k) \le 12288 C$ uniformly in box size. | [`Slab.lean`](../CoulombBEC/Slab.lean#L104) |

## 2. Canonical model, ground states, simplicity, and one-sided $f$-sum (22 theorems)

| # | Theorem in `Challenge.lean` | Summary | Proof module |
| ---: | --- | --- | --- |
| 9 | [`green_poisson`](../Challenge.lean#L424) | Periodic Fourier Poisson identity $t_p g_p = 1 - \delta_{p, 0}$ for $\ell > 0$. | [`Model.lean`](../CoulombBEC/Model.lean#L90) |
| 10 | [`point_heat_limit`](../Challenge.lean#L428) | Removal of heat regularization $e^{-s t_p} g_p \to g_p$ on the full $H^1$ form domain as $s \downarrow 0$. | [`Point.lean`](../CoulombBEC/Point.lean#L112) |
| 11 | [`coulomb_identity`](../Challenge.lean#L432) | Absolute summability and static-structure-factor identity $\mathcal{W}(\psi) = \frac{1}{4}\sum_p (S(p) - 1)/t_p$. | [`Density.lean`](../CoulombBEC/Density.lean#L65) |
| 12 | [`ground_exists`](../Challenge.lean#L437) | Existence of a real canonical bosonic ground state in every box ($\ell > 0$, $N \ge 1$). | [`Ground.lean`](../CoulombBEC/Ground.lean#L144) |
| 13 | [`complex_ground_exists`](../Challenge.lean#L439) | Existence of a complex canonical bosonic ground state in every box. | [`ComplexState.lean`](../CoulombBEC/ComplexState.lean#L34) |
| 14 | [`canonical_response`](../Challenge.lean#L441) | Existence of a parity-definite ground state and complete eigenbasis yielding a positive-frequency $f$-sum probability measure for all $p \ne 0$. | [`Spectrum.lean`](../CoulombBEC/Spectrum.lean#L78) |
| 15 | [`Eigen.regular`](../Challenge.lean#L456) | Periodic $H^2$ regularity of every symmetric variational eigenvector. | [`Clipping.lean`](../CoulombBEC/Clipping.lean#L132) |
| 16 | [`response_invariant`](../Challenge.lean#L458) | Independence of the real density response measure from the choice of complete orthonormal eigenbasis. | [`Invariant.lean`](../CoulombBEC/Invariant.lean#L89) |
| 17 | [`fSum_second`](../Challenge.lean#L461) | Exact second moment of the $f$-sum measure in terms of the longitudinal current quadratic form `currentForm`. | [`Moments.lean`](../CoulombBEC/Moments.lean#L44) |
| 18 | [`Ground.bottom`](../Challenge.lean#L554) | Equality of the symmetric bosonic ground energy and the unrestricted labelled $H^1$ infimum. | [`Symmetries.lean`](../CoulombBEC/Symmetries.lean#L76) |
| 19 | [`Ground.stationary`](../Challenge.lean#L556) | Weak Euler–Lagrange equation of a ground state against arbitrary (unsymmetrized) $H^1$ tests. | [`Symmetries.lean`](../CoulombBEC/Symmetries.lean#L88) |
| 20 | [`Ground.even`](../Challenge.lean#L559) | Momentum-inversion symmetry $\psi(-x) = \psi(x)$ of every real canonical ground state. | [`Symmetries.lean`](../CoulombBEC/Symmetries.lean#L86) |
| 21 | [`Ground.vacuum`](../Challenge.lean#L561) | Nonvanishing zero-momentum configuration amplitude $\psi(0) \ne 0$. | [`Symmetries.lean`](../CoulombBEC/Symmetries.lean#L97) |
| 22 | [`Ground.only_sign`](../Challenge.lean#L563) | Uniqueness of the real canonical ground state up to global sign $\varphi = \pm \psi$. | [`Symmetries.lean`](../CoulombBEC/Symmetries.lean#L100) |
| 23 | [`Ground.rest`](../Challenge.lean#L568) | Zero total momentum $\sum_i x_i = 0$ on the support of every ground state. | [`Rest.lean`](../CoulombBEC/Rest.lean#L56) |
| 24 | [`Ground.no_elastic`](../Challenge.lean#L570) | Vanishing elastic density overlap $\langle \psi, \rho_p \psi \rangle = 0$ for every $p \ne 0$. | [`Rest.lean`](../CoulombBEC/Rest.lean#L70) |
| 25 | [`ComplexGround.phase`](../Challenge.lean#L575) | Uniqueness of every complex canonical ground state up to a constant unit-modulus phase $u = z \psi$. | [`Phase.lean`](../CoulombBEC/Phase.lean#L38) |
| 26 | [`ComplexGround.q_eq`](../Challenge.lean#L578) | Equality of complex and real zero-mode condensate fractions `complexQ u = qZero ψ`. | [`Phase.lean`](../CoulombBEC/Phase.lean#L48) |
| 27 | [`complex_response_invariant`](../Challenge.lean#L583) | Invariance of `complexResponse` across all complex ground states and all complete real eigenbases. | [`ComplexResponse.lean`](../CoulombBEC/ComplexResponse.lean#L36) |
| 28 | [`one_sided_fsum`](../Challenge.lean#L587) | Strictly positive support ($(-\infty, 0]$ null), exact $f$-sum $\int \omega\thinspace d\mu_p = t_p$, and probability normalization of $\nu_p$ for every complex ground state and $p \ne 0$. | [`ComplexResponse.lean`](../CoulombBEC/ComplexResponse.lean#L60) |
| 29 | [`complex_window_rate`](../Challenge.lean#L593) | Volume-dependent Chebyshev window tail $C e_p^3 V \sqrt{(1 + \log d)/d}/\varepsilon^2$ for complex ground states. | [`ComplexResponse.lean`](../CoulombBEC/ComplexResponse.lean#L70) |
| 30 | [`complex_window_limit`](../Challenge.lean#L598) | Window concentration on bounded momentum bands whenever $V^2 (1 + \log d)/d \to 0$. | [`ComplexResponse.lean`](../CoulombBEC/ComplexResponse.lean#L78) |

## 3. Foldy energy bounds, averaged spread, and finite-box / one-sided depletion (21 theorems)

| # | Theorem in `Challenge.lean` | Summary | Proof module |
| ---: | --- | --- | --- |
| 31 | [`subcritical_bec`](../Challenge.lean#L449) | Preliminary condensation $q_0 \to 1$ when $d \to \infty$ and $\ell^2 / d \to 0$. | [`Bootstrap.lean`](../CoulombBEC/Bootstrap.lean#L148) |
| 32 | [`third_upper`](../Challenge.lean#L466) | Third-moment upper bound on `currentForm b ψ p + currentForm b ψ (-p)` in terms of `deviation b ψ`. | [`Third.lean`](../CoulombBEC/Third.lean#L52) |
| 33 | [`deviation_bound`](../Challenge.lean#L471) | Volume-uniform self-consistent bound `deviation b ψ ≤ staticConstant` for $d \ge 1$. | [`Bootstrap.lean`](../CoulombBEC/Bootstrap.lean#L96) |
| 34 | [`finite_bec`](../Challenge.lean#L474) | Explicit Poincaré-type bound $1 - q_0 \le (\mathrm{staticConstant}/(16\pi^2)) (\ell^2 / d)$ for $d \ge 1$. | [`Bootstrap.lean`](../CoulombBEC/Bootstrap.lean#L137) |
| 35 | [`spread_pair_bound`](../Challenge.lean#L477) | Modewise spread pair bound linking $\sigma_p^2 + \sigma_{-p}^2$ to $S(p) - t_p / e_p$. | [`Spread.lean`](../CoulombBEC/Spread.lean#L108) |
| 36 | [`foldy_lower`](../Challenge.lean#L486) | Volume-uniform discrete Foldy ground-state energy lower bound for $d \ge 1$. | [`FoldyLower.lean`](../CoulombBEC/FoldyLower.lean#L94) |
| 37 | [`foldy_upper`](../Challenge.lean#L489) | Volume-uniform discrete Foldy ground-state energy upper bound for $\ell \ge 1$ and every shell depth $m \in \mathbb{N}$. | [`FoldyUpper.lean`](../CoulombBEC/FoldyUpper.lean#L81) |
| 38 | [`uniform_static`](../Challenge.lean#L492) | Volume-uniform weighted $\ell^1$ static-structure-factor error bound for $\ell, d \ge 1$. | [`Bounds.lean`](../CoulombBEC/Bounds.lean#L18) |
| 39 | [`spread_rate`](../Challenge.lean#L496) | Volume-uniform momentum-averaged spread bound $V^{-1} \sum_q \sigma_q^2 / e_q^3 \le C \sqrt{(1 + \log d)/d}$. | [`Concentration.lean`](../CoulombBEC/Concentration.lean#L17) |
| 40 | [`static_and_spread_small`](../Challenge.lean#L503) | Uniform smallness of both the weighted static excess and averaged spread for $\ell \ge 1$ and $d \ge D(\varepsilon)$. | [`Window.lean`](../CoulombBEC/Window.lean#L48) |
| 41 | [`window_rate`](../Challenge.lean#L511) | Real parity-definite ground-state Chebyshev window bound for a single mode $p \ne 0$. | [`Concentration.lean`](../CoulombBEC/Concentration.lean#L26) |
| 42 | [`window_limit`](../Challenge.lean#L519) | Real parity-definite window concentration when $V^2 (1 + \log d)/d \to 0$. | [`Concentration.lean`](../CoulombBEC/Concentration.lean#L39) |
| 43 | [`finite_depletion`](../Challenge.lean#L531) | Explicit finite-size two-sided depletion bound in the mesoscopic `SmallBox` range. | [`Comparison.lean`](../CoulombBEC/Comparison.lean#L39) |
| 44 | [`finite_distance`](../Challenge.lean#L535) | Explicit $(1 + t_p)$-weighted occupation distance bound in the `SmallBox` range. | [`Asymptotics.lean`](../CoulombBEC/Asymptotics.lean#L29) |
| 45 | [`mesoscopic_errors`](../Challenge.lean#L541) | Vanishing depletion and weighted occupation errors when $\ell^2 / d^{3/4} \to 0$. | [`Asymptotics.lean`](../CoulombBEC/Asymptotics.lean#L81) |
| 46 | [`mesoscopic_coefficient`](../Challenge.lean#L547) | Exact coefficient $c_{\mathrm{dep}}$ in the mesoscopic joint limit $\ell \to \infty$, $\ell^2 / d^{3/4} \to 0$. | [`Asymptotics.lean`](../CoulombBEC/Asymptotics.lean#L110) |
| 47 | [`lower_all_boxes`](../Challenge.lean#L696) | Unrestricted-box one-sided lower bound on $d(1 - q_0)$ relative to $B(\ell)$ for $\ell \ge 1$, $P^4 \le d$. | [`Loss.lean`](../CoulombBEC/Loss.lean#L84) |
| 48 | [`one_sided_depletion`](../Challenge.lean#L703) | Vanishing positive part $\max(0, B(\ell) - d(1 - q_0)) \to 0$ as $d \to \infty$ uniformly in $\ell \ge 1$. | [`OneSided.lean`](../CoulombBEC/OneSided.lean#L38) |
| 49 | [`coefficient_lower`](../Challenge.lean#L708) | Eventual lower bound $d(1 - q_0) > c_{\mathrm{dep}} - \varepsilon$ in every joint limit $\ell, d \to \infty$. | [`OneSided.lean`](../CoulombBEC/OneSided.lean#L50) |
| 50 | [`occupation_of_depletion`](../Challenge.lean#L713) | Reduction of full $(1 + t_p)$-weighted occupation convergence to the upper depletion bound. | [`OneSided.lean`](../CoulombBEC/OneSided.lean#L61) |
| 51 | [`local_one_body`](../Challenge.lean#L721) | Convergence of the scaled local one-body density difference for all bounded physical displacement sequences as $d \to \infty$, $\ell \ge 1$. | [`OneBody.lean`](../CoulombBEC/OneBody.lean#L33) |

## 4. Hessian, contact deficit, electric field, and force residuals (16 theorems)

| # | Theorem in `Challenge.lean` | Summary | Proof module |
| ---: | --- | --- | --- |
| 52 | [`Ground.label_bound`](../Challenge.lean#L613) | Single-particle kinetic form inequality on arbitrary unsymmetrized $H^1$ states for $\ell \ge 1$. | [`LabelBound.lean`](../CoulombBEC/LabelBound.lean#L50) |
| 53 | [`Regular.contact_nonneg`](../Challenge.lean#L618) | Nonnegativity of the pair contact sum `contact f` for every $H^2$ state. | [`Contact.lean`](../CoulombBEC/Contact.lean#L52) |
| 54 | [`hessian_formula`](../Challenge.lean#L623) | Exact identity `hessianCost b ψ = (N(N - 1) - contact ψ) / (4N)`. | [`Hessian.lean`](../CoulombBEC/Hessian.lean#L41) |
| 55 | [`hessian_bounds`](../Challenge.lean#L626) | Elementary bounds $0 \le \mathrm{hessianCost} \le (N - 1)/4$. | [`Hessian.lean`](../CoulombBEC/Hessian.lean#L57) |
| 56 | [`fourth_bound`](../Challenge.lean#L629) | Control of the fourth momentum moment `fourthKinetic` by `hessianCost` and kinetic energy. | [`Hessian.lean`](../CoulombBEC/Hessian.lean#L82) |
| 57 | [`contact_regular_bound`](../Challenge.lean#L636) | Lower bound on `contact f` for $H^2$ states via momentum sampling at radius $R \ge 1$. | [`HessianRate.lean`](../CoulombBEC/HessianRate.lean#L59) |
| 58 | [`uniform_hessian`](../Challenge.lean#L641) | Volume-uniform subextensive bound `hessianCost + fourthKinetic ≤ C N / R^4` for $R^7 \le d$. | [`HessianRate.lean`](../CoulombBEC/HessianRate.lean#L30) |
| 59 | [`contact_deficit`](../Challenge.lean#L645) | Volume-uniform bound $0 \le (N(N - 1) - \mathrm{contact}\thinspace f)/N^2 \le 4 C / R^4$ for $R^7 \le d$. | [`HessianRate.lean`](../CoulombBEC/HessianRate.lean#L68) |
| 60 | [`Bottom.synth_bound`](../Challenge.lean#L654) | Volume-uniform weighted $\ell^2$ sampling bound for arbitrary families of labelled $H^1$ test vectors. | [`SuperpositionLimit.lean`](../CoulombBEC/SuperpositionLimit.lean#L35) |
| 61 | [`Ground.electric`](../Challenge.lean#L662) | Volume-uniform second-moment bound on tagged reciprocal-space electric fields (`fieldPower`). | [`Electric.lean`](../CoulombBEC/Electric.lean#L66) |
| 62 | [`Ground.acceleration_line`](../Challenge.lean#L668) | Exact weak density-acceleration identity $(\omega^2 - e_p^2)\langle g, \rho_p \psi \rangle = \mathrm{kineticStress} + \mathrm{forceForm} - \langle g, \rho_p \psi \rangle$. | [`Acceleration.lean`](../CoulombBEC/Acceleration.lean#L51) |
| 63 | [`densityForce_limit`](../Challenge.lean#L675) | Removal of the reciprocal-space transfer taper $P \to \infty$ on fixed-box force matrix elements. | [`DensityForce.lean`](../CoulombBEC/DensityForce.lean#L18) |
| 64 | [`force_approximation`](../Challenge.lean#L678) | Quadratic-form bound on the deviation `densityForce b P p ψ - densityMode p ψ` for $P^{11} \le d$. | [`DensityForce.lean`](../CoulombBEC/DensityForce.lean#L35) |
| 65 | [`spread_residual`](../Challenge.lean#L685) | Reduction of modewise spread to the resolvent-filtered `shortStress` spectral sum plus $2 C / P^4$. | [`DensityForce.lean`](../CoulombBEC/DensityForce.lean#L51) |
| 66 | [`collision_bound`](../Challenge.lean#L732) | Isolation of the capped short-range reciprocal potential $\min(1, t_q / P^2) / t_q$ in the spread sum. | [`CollisionSource.lean`](../CoulombBEC/CollisionSource.lean#L51) |
| 67 | [`physical_residual`](../Challenge.lean#L783) | Localization of the residual spectral source to a smooth physical ball of radius $0 < R < \ell/2$. | [`PhysicalResidual.lean`](../CoulombBEC/PhysicalResidual.lean#L41) |

## 5. Position-space law, point-charge equation, large deviations, and confined paths (13 theorems)

| # | Theorem in `Challenge.lean` | Summary | Proof module |
| ---: | --- | --- | --- |
| 68 | [`canonical_position`](../Challenge.lean#L740) | Existence and unit $L^2(\mathrm{boxHaar})$ normalization of the position-space ground wave function $F$. | [`PositionStatistics.lean`](../CoulombBEC/PositionStatistics.lean#L57) |
| 69 | [`uniform_marginal`](../Challenge.lean#L743) | Volume- and density-uniform $k$-particle marginal density bound $C(k)$ relative to Haar probability for $\ell, d \ge 1$. | [`PositionStatistics.lean`](../CoulombBEC/PositionStatistics.lean#L65) |
| 70 | [`uniform_crowding`](../Challenge.lean#L749) | Exponential upper tail $2^{-(2n+4)}$ for the particle count in any physical ball of radius $1/(8\pi)$. | [`PositionStatistics.lean`](../CoulombBEC/PositionStatistics.lean#L79) |
| 71 | [`simultaneous_crowding`](../Challenge.lean#L757) | Exponential upper tail $2^{-(2n+4)}$ for sums of local counts over arbitrary grid subsets (`cellDiv ℓ = 128 ⌈ℓ⌉`). | [`StatisticsBounds.lean`](../CoulombBEC/StatisticsBounds.lean#L42) |
| 72 | [`local_square_form`](../Challenge.lean#L764) | Quadratic-form bound on sums of squared local cell counts against finite Fourier test waves. | [`StatisticsBounds.lean`](../CoulombBEC/StatisticsBounds.lean#L55) |
| 73 | [`uniform_annulus`](../Challenge.lean#L772) | Volume-uniform second-moment bound on short-range inverse-square pair forces in annuli $\delta < r \le R < \ell/2$. | [`StatisticsBounds.lean`](../CoulombBEC/StatisticsBounds.lean#L68) |
| 74 | [`canonical_point_equation`](../Challenge.lean#L795) | Neutralized periodic Green function $G(z) = (4\pi r)^{-1} + H(z)$ ($r \le \ell/8$) and a.e. position-space eigen-equation for every complex ground state. | [`CanonicalEquation.lean`](../CoulombBEC/CanonicalEquation.lean#L29) |
| 75 | [`uniform_velocity`](../Challenge.lean#L807) | Volume-uniform bound $\le C(R) N / P^2$ on short-range $1/(dr)$ sums weighted by squared particle gradients ($P^7 \le d$). | [`CanonicalEquation.lean`](../CoulombBEC/CanonicalEquation.lean#L78) |
| 76 | [`uniform_shortage`](../Challenge.lean#L838) | Variational floor across the full labelled complex $H^1$ domain and joint exponential shortage tail $\exp(-2 c d k)$ on separated balls ($R \ge 40$, $\ell > 2R$). | [`UniformShortage.lean`](../CoulombBEC/UniformShortage.lean#L17) |
| 77 | [`uniform_field`](../Challenge.lean#L861) | Exponential tail $\exp(-c d k)$ for simultaneous large local $L^2$ point-field oscillations modulo constants at separated centres of quadratic growth. | [`UniformField.lean`](../CoulombBEC/UniformField.lean#L30) |
| 78 | [`canonical_product`](../Challenge.lean#L880) | Free periodic heat kernel with uniform Gaussian moment and $L^2$ convergence of alternating point-potential product steps for $\ell > 2$. | [`CanonicalProduct.lean`](../CoulombBEC/CanonicalProduct.lean#L18) |
| 79 | [`uniform_confined`](../Challenge.lean#L913) | Normalization of dyadic point-potential trajectory weights and exponential tail $\exp(-c d k)$ for simultaneous shortages of confined short trajectories. | [`UniformConfined.lean`](../CoulombBEC/UniformConfined.lean#L17) |
| 80 | [`tight_depletion`](../Challenge.lean#L852) | Implication from uniform infrared occupation tightness to all-box depletion and weighted occupation convergence. | [`TightDepletion.lean`](../CoulombBEC/TightDepletion.lean#L26) |

## 6. All-box BEC, exact depletion limits, and all-mode plasmon concentration (10 theorems)

| # | Theorem in `Challenge.lean` | Summary | Proof module |
| ---: | --- | --- | --- |
| 81 | [`longitudinal_concentration`](../Challenge.lean#L817) | Volume-uniform absolute mean-square and Chebyshev window concentration of $\nu_p$ at $e_p$ on every bounded band $0 < t_p \le M$. | [`UniformResponse.lean`](../CoulombBEC/UniformResponse.lean#L42) |
| 82 | [`longitudinal_limit`](../Challenge.lean#L828) | Filter limit $\int (\omega - e_p)^2\thinspace d\nu_p \to 0$ as $d \to \infty$ for bounded momenta and arbitrary $\ell \ge 1$. | [`UniformResponse.lean`](../CoulombBEC/UniformResponse.lean#L60) |
| 83 | [`all_box_errors`](../Challenge.lean#L937) | Unconditional convergence of $d(1 - q_0) - B(\ell)$ and `occupationDistance` to $0$ as $d \to \infty$, $\ell \ge 1$. | [`AllBoxDepletion.lean`](../CoulombBEC/AllBoxDepletion.lean#L17) |
| 84 | [`depletion_coefficient`](../Challenge.lean#L943) | Joint large-volume high-density limit $d(1 - q_0) \to \Gamma(1/4)^2/(96\pi^{5/2})$ at arbitrary relative rates of $\ell, d \to \infty$. | [`AllBoxDepletion.lean`](../CoulombBEC/AllBoxDepletion.lean#L24) |
| 85 | [`uniform_depletion`](../Challenge.lean#L948) | Single density threshold $D(\varepsilon) \ge 1$ for both $\lvert d(1 - q_0) - B(\ell) \rvert < \varepsilon$ and `occupationDistance < ε` across all $\ell \ge 1$. | [`AllBoxDepletion.lean`](../CoulombBEC/AllBoxDepletion.lean#L31) |
| 86 | [`uniform_bec`](../Challenge.lean#L953) | Uniform BEC bound $0 \le 1 - q_0 \le (972 c_{\mathrm{dep}} + 1) / d$ for all $\ell \ge 1$ and $d \ge D$. | [`AllBoxDepletion.lean`](../CoulombBEC/AllBoxDepletion.lean#L44) |
| 87 | [`high_density_bec`](../Challenge.lean#L958) | Filter limit $q_0 \to 1$ as $d \to \infty$ uniformly over $\ell \ge 1$. | [`AllBoxDepletion.lean`](../CoulombBEC/AllBoxDepletion.lean#L53) |
| 88 | [`atomic_depletion`](../Challenge.lean#L963) | Atomic-unit limit $(1 - q_0)/r_s^{3/4} \to (16\pi)^{3/4}(4\pi/3)^{1/4} c_{\mathrm{dep}}$ as $r_s \downarrow 0$ and $\ell \to \infty$ arbitrarily. | [`AtomicDepletion.lean`](../CoulombBEC/AtomicDepletion.lean#L17) |
| 89 | [`longitudinal_rate`](../Challenge.lean#L972) | All-mode relative second-moment rate $e_p^{-2}\int (\omega - e_p)^2\thinspace d\nu_p \le C t_p / (d^{2/7} \max(1, \lVert p \rVert)^3)$ for $\ell, d \ge 1$, $p \ne 0$. | [`AllFrequencies.lean`](../CoulombBEC/AllFrequencies.lean#L43) |
| 90 | [`relative_concentration`](../Challenge.lean#L979) | Single density threshold $D(\varepsilon) \ge 1$ for relative mean-square and window concentration at $e_p$ across all $\ell \ge 1$ and all $p \ne 0$. | [`AllFrequencies.lean`](../CoulombBEC/AllFrequencies.lean#L60) |
