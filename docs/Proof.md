# Mathematical Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Theorem index](Theorems.md) ·
[Verification](Verification.md)

This guide presents a self-contained mathematical roadmap of the formal proof
of all 90 comparison targets in [`Solution.lean`](../Solution.lean) (specified
independently in [`Challenge.lean`](../Challenge.lean) and checked via
[`comparator.json`](../comparator.json)). Every stage links directly to the
corresponding Lean 4.36.0 modules under [`CoulombBEC/`](../CoulombBEC/).

## Stage overview

| Stage | Mathematical content | Top-level entry modules |
| --- | --- | --- |
| 1 | Bogoliubov profile, $\Gamma(1/4)^2/(96\pi^{5/2})$ integral, atomic units, slab detection | [`Radial.lean`](../CoulombBEC/Radial.lean), [`Lattice.lean`](../CoulombBEC/Lattice.lean), [`Shells.lean`](../CoulombBEC/Shells.lean), [`Units.lean`](../CoulombBEC/Units.lean), [`Slab.lean`](../CoulombBEC/Slab.lean), [`Infrared.lean`](../CoulombBEC/Infrared.lean) |
| 2 | Canonical form domain, ground states, $H^2$ regularity, simplicity, and one-sided $f$-sum | [`Ground.lean`](../CoulombBEC/Ground.lean), [`Parseval.lean`](../CoulombBEC/Parseval.lean), [`Operator.lean`](../CoulombBEC/Operator.lean), [`Simple.lean`](../CoulombBEC/Simple.lean), [`Symmetries.lean`](../CoulombBEC/Symmetries.lean), [`Phase.lean`](../CoulombBEC/Phase.lean), [`ComplexResponse.lean`](../CoulombBEC/ComplexResponse.lean) |
| 3 | Static-structure bootstrap, discrete Foldy lower/upper bounds, and averaged spread | [`Third.lean`](../CoulombBEC/Third.lean), [`Bootstrap.lean`](../CoulombBEC/Bootstrap.lean), [`FoldyLower.lean`](../CoulombBEC/FoldyLower.lean), [`FoldyUpper.lean`](../CoulombBEC/FoldyUpper.lean), [`Concentration.lean`](../CoulombBEC/Concentration.lean), [`Asymptotics.lean`](../CoulombBEC/Asymptotics.lean), [`OneSided.lean`](../CoulombBEC/OneSided.lean), [`OneBody.lean`](../CoulombBEC/OneBody.lean) |
| 4 | Hessian, fourth moments, electric fields, and localized force residuals | [`HessianRate.lean`](../CoulombBEC/HessianRate.lean), [`DensityForce.lean`](../CoulombBEC/DensityForce.lean), [`CollisionSource.lean`](../CoulombBEC/CollisionSource.lean), [`PhysicalResidual.lean`](../CoulombBEC/PhysicalResidual.lean) |
| 5 | Position-space law, point-charge equation, marginals, crowding, and velocity-weighted sums | [`PositionStatistics.lean`](../CoulombBEC/PositionStatistics.lean), [`StatisticsBounds.lean`](../CoulombBEC/StatisticsBounds.lean), [`CanonicalEquation.lean`](../CoulombBEC/CanonicalEquation.lean) |
| 6 | Modewise and all-frequency longitudinal plasmon concentration | [`UniformResponse.lean`](../CoulombBEC/UniformResponse.lean), [`HighDecay.lean`](../CoulombBEC/HighDecay.lean), [`AllFrequencies.lean`](../CoulombBEC/AllFrequencies.lean) |
| 7 | Simultaneous shortages, point-field oscillations, product formula, and confined paths | [`UniformShortage.lean`](../CoulombBEC/UniformShortage.lean), [`UniformField.lean`](../CoulombBEC/UniformField.lean), [`CanonicalProduct.lean`](../CoulombBEC/CanonicalProduct.lean), [`UniformConfined.lean`](../CoulombBEC/UniformConfined.lean) |
| 8 | Confined-path slab transfers, infrared windows, and all-box BEC / exact depletion | [`PeriodicDetours.lean`](../CoulombBEC/PeriodicDetours.lean), [`WindowLimit.lean`](../CoulombBEC/WindowLimit.lean), [`UniformWindow.lean`](../CoulombBEC/UniformWindow.lean), [`AllBoxDepletion.lean`](../CoulombBEC/AllBoxDepletion.lean), [`AtomicDepletion.lean`](../CoulombBEC/AtomicDepletion.lean) |

---

## 1. Bogoliubov profile, continuum constant, and deterministic slab detection

In plasma units on a periodic cube of side $\ell > 0$, set
$p = (2\pi/\ell) k$ ($k \in \mathbb{Z}^3$), $t_p = \lVert p \rVert^2$,
$e_p = \sqrt{1 + t_p^2}$, and
$h_p = (e_p - t_p)^2 / (4 t_p e_p)$ for $p \ne 0$ ($h_0 = 0$).
To evaluate the continuum depletion integral without a beta-integral
substitution, [`Radial.lean`](../CoulombBEC/Radial.lean) applies Fubini's
theorem to $x \exp(-x^4 - (xy)^4)$ on $(0, \infty)^2$ to obtain

$$
\int_0^\infty \frac{dr}{\sqrt{1 + r^4}} = \frac{\Gamma(1/4)^2}{4\sqrt{\pi}},
$$

and integrates the exact primitive $r (\sqrt{1+r^4} - r^2)$ (which vanishes at
$0$ and $\infty$) to deduce

$$
\frac{1}{(2\pi)^3} \int_{\mathbb{R}^3} \frac{(\sqrt{1 + \lVert p \rVert^4} - \lVert p \rVert^2)^2}{4 \lVert p \rVert^2 \sqrt{1 + \lVert p \rVert^4}}\thinspace dp
  = \frac{\Gamma(1/4)^2}{96\pi^{5/2}} =: c_{\mathrm{dep}}.
$$

[`Cells.lean`](../CoulombBEC/Cells.lean) and
[`Lattice.lean`](../CoulombBEC/Lattice.lean) partition $\mathbb{R}^3$ into
half-open reciprocal-lattice cubes (with the $0$-cube mapped to $0$) and
dominate every sampled profile uniformly by an integrable radial envelope
$81\thinspace \mathrm{envelope}(\lVert x \rVert)$. This gives the uniform bound
$B(\ell) = V^{-1} \sum_{p \ne 0} h_p \le 972 c_{\mathrm{dep}}$ for all
$\ell > 0$, summability of $(1 + t_p) h_p$, and convergence
$B(\ell) \to c_{\mathrm{dep}}$ as $\ell \to \infty$
([`boxSum_limit`](../Challenge.lean#L404)).
[`Shells.lean`](../CoulombBEC/Shells.lean) establishes the uniform shell
truncation bound $\lvert \mathrm{bandSum}(\ell, u, U) - B(\ell) \rvert \le H u + H/U$
with $H = 1944 c_{\mathrm{dep}}$, and [`Units.lean`](../CoulombBEC/Units.lean)
proves the exact conversion to atomic units
$c_{\mathrm{dep}}/d = (16\pi)^{3/4}(4\pi/3)^{1/4} c_{\mathrm{dep}}\thinspace r_s^{3/4}$.

[`Infrared.lean`](../CoulombBEC/Infrared.lean) proves the elementary separation
lemma [`infrared_depletion`](../Challenge.lean#L386), isolating the small-momentum
subset sum below a cutoff $u$ from the kinetic-weighted error. Finally,
[`Slab.lean`](../CoulombBEC/Slab.lean) proves [`slab_detection`](../Challenge.lean#L418):
for $n \ge 96$, testing cosines along three line segments of length
$\lfloor n/24 \rfloor$ inside an admissible offset box and applying five
doublings of $1 - \cos(x + y) \le 2((1 - \cos x) + (1 - \cos y))$ reaches a
full period and controls $\sum_{k \in s} f(k) \le 12288 C$ independently of
box side and set cardinality whenever every $k \in s$ has a nontrivial
non-aliased coordinate $0 < \lvert k_i \rvert < n$.

---

## 2. Canonical model, ground-state simplicity, and one-sided $f$-sum

[`Model.lean`](../CoulombBEC/Model.lean),
[`Density.lean`](../CoulombBEC/Density.lean), and
[`Point.lean`](../CoulombBEC/Point.lean) construct the neutralized periodic
Coulomb form on the full $N$-particle periodic $H^1$ domain without any UV or
occupation cutoff, proving the discrete Poisson identity
([`green_poisson`](../Challenge.lean#L424)), the static-structure-factor
identity ([`coulomb_identity`](../Challenge.lean#L432)), and heat-smearing
removal ([`point_heat_limit`](../Challenge.lean#L428)).

At fixed box ($\ell > 0$, $N \ge 1$), [`Coercive.lean`](../CoulombBEC/Coercive.lean),
[`Compact.lean`](../CoulombBEC/Compact.lean), and
[`Ground.lean`](../CoulombBEC/Ground.lean) establish coercivity, compactness
of bounded-form subsets, and lower semicontinuity to construct a real canonical
ground state ([`ground_exists`](../Challenge.lean#L437));
[`ComplexState.lean`](../CoulombBEC/ComplexState.lean) extends this to complex
states. [`Parseval.lean`](../CoulombBEC/Parseval.lean) constructs a maximal
orthonormal family of symmetric variational eigenvectors (`Complete b S`) and
proves Parseval and spectral-form expansions.
[`Operator.lean`](../CoulombBEC/Operator.lean) and
[`Clipping.lean`](../CoulombBEC/Clipping.lean) test the eigen-equation against
truncated kinetic multipliers $\min(a + T, L) \psi$ to prove $H^2$ regularity
of every symmetric eigenvector ([`Eigen.regular`](../Challenge.lean#L456)).

To prove uniqueness and simplicity without invoking Perron–Frobenius on
infinite matrices directly, [`Positivity.lean`](../CoulombBEC/Positivity.lean),
[`Connected.lean`](../CoulombBEC/Connected.lean),
[`Simple.lean`](../CoulombBEC/Simple.lean), and
[`Symmetries.lean`](../CoulombBEC/Symmetries.lean) pass to position space via
a logarithmic connectedness estimate: every minimizer over the unrestricted
labelled $H^1$ domain is strictly determined by its zero-momentum amplitude
$\psi(0) \ne 0$, which simultaneously forces bosonic symmetry
([`Ground.bottom`](../Challenge.lean#L554)), even momentum parity
([`Ground.even`](../Challenge.lean#L559)), uniqueness up to $\pm 1$
([`Ground.only_sign`](../Challenge.lean#L563)), zero total momentum
([`Ground.rest`](../Challenge.lean#L568)), vanishing elastic density matrix
element for $p \ne 0$ ([`Ground.no_elastic`](../Challenge.lean#L570)), and
uniqueness up to a constant phase for all complex ground states
([`ComplexGround.phase`](../Challenge.lean#L575)). Together with
[`Invariant.lean`](../CoulombBEC/Invariant.lean) and
[`ComplexResponse.lean`](../CoulombBEC/ComplexResponse.lean), this yields
basis- and phase-invariant density response measures with strictly positive
frequency support, exact first moment $t_p$, and probability $f$-sum measure
$\nu_p$ ([`one_sided_fsum`](../Challenge.lean#L587)).

---

## 3. Static-structure bootstrap, Foldy bounds, and preliminary depletion

[`Moments.lean`](../CoulombBEC/Moments.lean) and
[`Third.lean`](../CoulombBEC/Third.lean) compute the exact second moment of
$\nu_p$ via the continuity equation and bound the third-moment double
commutator of the unsmoothed point Coulomb interaction (using $H^2$ regularity
and an algebraic second-difference bound on the angular kernel
$4 (p \cdot q)^2 / \lVert q \rVert^2$) to obtain
[`third_upper`](../Challenge.lean#L466). Splitting the Coulomb-weighted
structure-factor deviation at radius $u = 1 + 12 H$,
[`Bootstrap.lean`](../CoulombBEC/Bootstrap.lean) closes a self-consistent
inequality uniformly in volume for all $d \ge 1$:
`deviation b ψ ≤ staticConstant` ([`deviation_bound`](../Challenge.lean#L471)),
giving uniform kinetic energy per volume $\mathcal{T}/V \le \mathrm{staticConstant}/4$
and the preliminary Poincaré bound $1 - q_0 \le C \ell^2 / d$
([`finite_bec`](../Challenge.lean#L474)).

[`FoldyLower.lean`](../CoulombBEC/FoldyLower.lean) proves the volume-uniform
discrete Foldy lower bound ([`foldy_lower`](../Challenge.lean#L486)) by
variational finite differences: rescaling box side length $\ell \mapsto r \ell$
at fixed $N$ maps the coupled interaction $g = r^4 \in [0, 1]$ back to unit
coupling, and summing right-endpoint tangent steps as the mesh vanishes avoids
assuming differentiability of the ground-state energy.
[`Mixed.lean`](../CoulombBEC/Mixed.lean),
[`Quartic.lean`](../CoulombBEC/Quartic.lean), and
[`FoldyUpper.lean`](../CoulombBEC/FoldyUpper.lean) construct canonical
fixed-particle-number ($N$) paired trial states supported on finite reflection-symmetric momentum
shells, bound the quartic exchange and pair-creation remainder by a dyadic
convolution estimate, and remove the ultraviolet cutoff to prove
[`foldy_upper`](../Challenge.lean#L489). Comparing the lower and upper energy
bounds yields [`uniform_static`](../Challenge.lean#L492), the momentum-averaged
spread rate [`spread_rate`](../Challenge.lean#L496), explicit two-sided errors
in the mesoscopic `SmallBox` window ([`finite_depletion`](../Challenge.lean#L531),
[`finite_distance`](../Challenge.lean#L535)), the unrestricted-box one-sided
depletion lower bound ([`lower_all_boxes`](../Challenge.lean#L696),
[`one_sided_depletion`](../Challenge.lean#L703)), and convergence of the scaled
local one-body kernel for bounded physical displacements
([`local_one_body`](../Challenge.lean#L721)).

---

## 4. Hessian, fourth moments, electric fields, and localized force residuals

Removing the volume factor $V$ from the single-mode response bound requires
higher-order volume-uniform regularity. [`LabelBound.lean`](../CoulombBEC/LabelBound.lean),
[`Contact.lean`](../CoulombBEC/Contact.lean),
[`Hessian.lean`](../CoulombBEC/Hessian.lean), and
[`HessianRate.lean`](../CoulombBEC/HessianRate.lean) relate the momentum
Hessian cost to the pair contact sum `contact ψ`, derive a lower bound on
`contact` by sampling at radius $R \ge 1$, and prove that
`hessianCost + fourthKinetic ≤ hessianConstant * N / R^4` whenever $R^7 \le d$
([`uniform_hessian`](../Challenge.lean#L641),
[`contact_deficit`](../Challenge.lean#L645)).
[`SuperpositionLimit.lean`](../CoulombBEC/SuperpositionLimit.lean) and
[`Electric.lean`](../CoulombBEC/Electric.lean) establish a volume-uniform
sampling estimate for labelled vector families and bound the second moment of
tagged reciprocal-space electric fields ([`Ground.electric`](../Challenge.lean#L662)).

[`Acceleration.lean`](../CoulombBEC/Acceleration.lean) derives the exact weak
density-acceleration identity
$(\omega^2 - e_p^2)\langle g, \rho_p \psi \rangle = \mathrm{kineticStress} + \mathrm{forceForm} - \langle g, \rho_p \psi \rangle$
([`Ground.acceleration_line`](../Challenge.lean#L668)).
[`DensityForce.lean`](../CoulombBEC/DensityForce.lean) replaces the smoothed
long-range portion of the Coulomb force by `densityMode p ψ` up to a
volume-independent error $O(P^{-4})$ for $P^{11} \le d$, reducing the spread
bound to the resolvent-filtered `shortStress` spectral sum
([`spread_residual`](../Challenge.lean#L685)).
[`CollisionSource.lean`](../CoulombBEC/CollisionSource.lean) separates the
regular kinetic stress from the capped short-range reciprocal potential
$\min(1, t_q / P^2)/t_q$ ([`collision_bound`](../Challenge.lean#L732)), and
[`PhysicalResidual.lean`](../CoulombBEC/PhysicalResidual.lean) further localizes
the residual source to a smooth physical ball of radius $0 < R < \ell / 2$
([`physical_residual`](../Challenge.lean#L783)).

---

## 5. Position-space statistics, point-charge equation, and velocity incidence

Passing to the torus configuration space $(\mathbb{T}^3)^N$ with probability
Haar measure `boxHaar b.N`,
[`PositionStatistics.lean`](../CoulombBEC/PositionStatistics.lean) constructs
the $L^2$ representative $F$ of every complex ground state
([`canonical_position`](../Challenge.lean#L740)), proves volume- and
density-uniform $k$-particle marginal density bounds $C(k)$
([`uniform_marginal`](../Challenge.lean#L743)) via `MarginalFlow` and
`JointMarginal`, and establishes the exponential ball crowding bound
$2^{-(2n+4)}$ ([`uniform_crowding`](../Challenge.lean#L749)) using simultaneous
variational charge estimates localized with a trigonometric partition.
[`StatisticsBounds.lean`](../CoulombBEC/StatisticsBounds.lean) extends crowding
to arbitrary subsets of the grid of mesh $1/(128 \lceil \ell \rceil)$
([`simultaneous_crowding`](../Challenge.lean#L757)), proves the quadratic-form
estimate [`local_square_form`](../Challenge.lean#L764), and bounds the annulus
second moment of inverse-square pair forces
([`uniform_annulus`](../Challenge.lean#L772)).

[`PairLaw.lean`](../CoulombBEC/PairLaw.lean),
[`PositionOperator.lean`](../CoulombBEC/PositionOperator.lean),
[`SiteSeries.lean`](../CoulombBEC/SiteSeries.lean), and
[`CanonicalEquation.lean`](../CoulombBEC/CanonicalEquation.lean) identify the
neutralized periodic Green function $G(z) = (4\pi r)^{-1} + H(z)$ for
$r \le \ell / 8$ and prove the almost-everywhere position-space Schrödinger
equation $L + W_\ell F = E_0 F$ for every complex ground state
([`canonical_point_equation`](../Challenge.lean#L795)). Combining crossed
incidence bounds up to five particle labels (`OffDiagonalBall`) with a
divergence-based localized Hardy estimate (`HardyEstimate`, whose gradient
prefactor $4$ is independent of the number of spectator particles) and the
fourth-moment bound yields the volume-uniform short-range velocity weight bound
$\le C(R) N / P^2$ for $P^7 \le d$
([`uniform_velocity`](../Challenge.lean#L807)).

---

## 6. Bounded-band and all-frequency longitudinal plasmon concentration

To eliminate the residual short-range singular source in
[`physical_residual`](../Challenge.lean#L783),
[`DoubleIdentity.lean`](../CoulombBEC/DoubleIdentity.lean),
[`TransportCorrection.lean`](../CoulombBEC/TransportCorrection.lean),
[`StableResponse.lean`](../CoulombBEC/StableResponse.lean),
[`NearForceBudget.lean`](../CoulombBEC/NearForceBudget.lean),
[`HessianDifference.lean`](../CoulombBEC/HessianDifference.lean),
[`WidthContinuity.lean`](../CoulombBEC/WidthContinuity.lean), and
[`UniformResponse.lean`](../CoulombBEC/UniformResponse.lean) introduce a moving
antisymmetric vector field that cancels the leading singular pair force on
isolated collisions while requiring only $H^2$ regularity of each eigenvector.
Removing the inner smoothing radius by dominated convergence at fixed box and
bounding the remaining transport and spectator terms via the velocity,
crowding, annulus, and collision bounds yields an explicit error function
`widthError` continuous up to $(1/P, 1/d, t_p) = (0, 0, 0)$. Compactness of
$[0, M]$ produces a single density threshold $D(M, \varepsilon)$ valid across
all $\ell \ge 1$ and all $0 < t_p \le M$
([`longitudinal_concentration`](../Challenge.lean#L817),
[`longitudinal_limit`](../Challenge.lean#L828)).

For arbitrary unbounded wave vectors $p \ne 0$,
[`FrequencyPowers.lean`](../CoulombBEC/FrequencyPowers.lean),
[`ElementaryPowers.lean`](../CoulombBEC/ElementaryPowers.lean),
[`BlockFrequency.lean`](../CoulombBEC/BlockFrequency.lean),
[`BlockCost.lean`](../CoulombBEC/BlockCost.lean),
[`BlockSeries.lean`](../CoulombBEC/BlockSeries.lean),
[`HighDecay.lean`](../CoulombBEC/HighDecay.lean), and
[`AllFrequencies.lean`](../CoulombBEC/AllFrequencies.lean) partition the
excitation spectrum into dyadic blocks
$\kappa^6 \le (\omega + e_p) / e_p \le (2\kappa)^6$ ($\kappa = 2^m$) and choose
block-dependent smoothing radii $(16 P v \kappa^2)^{-1}$ where
$v = \max(1, \lVert p \rVert)$ and $P^7 \le d$. Opposite transfer orientations
cancel to first order (including at the cutoff boundary), and the transport
correction is supported on configurations with a close pair, gaining seven
powers of the smoothing radius. Thus a block cost of order $\kappa^{10}$ is
divided by a spectral factor $\kappa^{12}$, summing geometrically over $\kappa$
to yield the all-mode relative spread bound
$C t_p / (d^{2/7} \max(1, \lVert p \rVert)^3)$
([`longitudinal_rate`](../Challenge.lean#L972),
[`relative_concentration`](../Challenge.lean#L979)).

---

## 7. Shortages, point-field oscillations, product formula, and confined paths

[`NetworkFloor.lean`](../CoulombBEC/NetworkFloor.lean),
[`AverageLoss.lean`](../CoulombBEC/AverageLoss.lean),
[`SpatialRule.lean`](../CoulombBEC/SpatialRule.lean),
[`FixedRates.lean`](../CoulombBEC/FixedRates.lean),
[`ComplexTrial.lean`](../CoulombBEC/ComplexTrial.lean), and
[`UniformShortage.lean`](../CoulombBEC/UniformShortage.lean) establish the
joint shortage floor $H - E_0 + C n \ge \alpha d k$ throughout the labelled
complex $H^1$ domain by moving particles independently conditional on the
initial configuration with crowding-damped rates; an exponential test then
gives the joint shortage probability bound $\exp(-2 c d k)$ on separated balls
of radius $R \ge 40$ ([`uniform_shortage`](../Challenge.lean#L838)).

[`UniformField.lean`](../CoulombBEC/UniformField.lean) (building on
`UsableSite` and third-difference probe nets) bounds the local $L^2$
oscillation of the point-charge field modulo constants on balls of radius
$T \ge 1$ at separated centres with quadratic growth bound $L \ge 1$: combining
excessive local counts, shortages, and probe-net increments (allowing different
sites to fail different tests) yields the exponential tail $\exp(-c d k)$
([`uniform_field`](../Challenge.lean#L861)).

[`HeatPushforward.lean`](../CoulombBEC/HeatPushforward.lean),
[`JointMove.lean`](../CoulombBEC/JointMove.lean),
[`GroundProduct.lean`](../CoulombBEC/GroundProduct.lean), and
[`CanonicalProduct.lean`](../CoulombBEC/CanonicalProduct.lean) prove the
short-time product formula for $\ell > 2$ using the genuine singular point
potential $W_\ell$, stabilizing powers of the nonsymmetric step via smooth
lower approximations and vanishing first-order error from the a.e.
point-charge eigen-equation and $H^2$ regularity
([`canonical_product`](../Challenge.lean#L880)).
[`GateCondition.lean`](../CoulombBEC/GateCondition.lean),
[`DyadicPrice.lean`](../CoulombBEC/DyadicPrice.lean),
[`ContinuumTransfer.lean`](../CoulombBEC/ContinuumTransfer.lean),
[`PathMass.lean`](../CoulombBEC/PathMass.lean), and
[`UniformConfined.lean`](../CoulombBEC/UniformConfined.lean) combine the joint
shortage and field tests with twelve-direction dyadic excursion pricing to
establish normalization of dyadic point-potential trajectory weights and the
exponential simultaneous confined-trajectory shortage tail $\exp(-c d k)$
([`uniform_confined`](../Challenge.lean#L913)).

---

## 8. Confined-path slab transfers and all-box BEC with exact depletion

The final stage removes the $\ell^2$ Poincaré factor from the infrared
occupation estimate to prove all-box BEC and exact depletion without any volume
ceiling. [`TightDepletion.lean`](../CoulombBEC/TightDepletion.lean) and
[`WindowLimit.lean`](../CoulombBEC/WindowLimit.lean) show via
[`slab_detection`](../Challenge.lean#L418) that controlling long-distance
one-particle window transfers (`WindowTest`) suffices to force uniform infrared
tightness and hence all-box depletion and weighted occupation convergence.

To prove `WindowTest` uniformly in the box side:

1. Over a volume-independent short time horizon $\tau$, the point potential is
   capped at collisions and approximated on a refined spatial grid where the
   endpoint and finitely many trajectory estimates hold simultaneously.
2. One particle is transferred between two parallel square arrays using
   confined trajectories. Eleven combinatorial detour and tile modules
   ([`PeriodicDetours.lean`](../CoulombBEC/PeriodicDetours.lean) and
   [`TileAverages.lean`](../CoulombBEC/TileAverages.lean)–[`TileScales.lean`](../CoulombBEC/TileScales.lean),
   adapting the periodic-detour and packed-witness combinatorics of
   [`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean/blob/7a1e0cbc6633c42036516b65c4211b0ca1f0aad2/BH/ChoicesOfPaths.lean)
   to inverse-square transverse decay on the periodic continuum grid) bound the
   intersection cost of paired transfer routes by a quantity vanishing with
   array width independently of separation.
3. Population caps on both faces are controlled through a broader outer weight
   whose variance is bounded via Parseval in the common translation variable
   using the static structure factor (`PopulationVariance`), while local
   displacement costs are controlled by `Walk.uniform_dissipation`
   ([`UniformDissipation.lean`](../CoulombBEC/UniformDissipation.lean)).
4. [`UniformWindow.lean`](../CoulombBEC/UniformWindow.lean) chooses the time
   horizon and transverse width first (`Fluct.tune`), then sets independent
   thresholds on density and box side (`Fluct.sufficient`), uses a common
   spatial subdivision across all detecting displacements (`Fluct.common_grid`),
   and replaces the discrete arrival wave by the true canonical ground state
   (`Fluct.window_stable`).
5. [`AllBoxDepletion.lean`](../CoulombBEC/AllBoxDepletion.lean) and
   [`AtomicDepletion.lean`](../CoulombBEC/AtomicDepletion.lean) combine
   `Fluct.uniform_window` with `window_depletion_limit`, `boxSum_limit`, and
   `atomic_conversion` to prove [`all_box_errors`](../Challenge.lean#L937),
   [`depletion_coefficient`](../Challenge.lean#L943),
   [`uniform_depletion`](../Challenge.lean#L948),
   [`uniform_bec`](../Challenge.lean#L953),
   [`high_density_bec`](../Challenge.lean#L958), and
   [`atomic_depletion`](../Challenge.lean#L963).
