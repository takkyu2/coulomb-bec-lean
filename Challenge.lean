module
public import Mathlib

@[expose] public section
noncomputable section
open Filter Finset Real Topology

namespace CoulombBEC

/-- Bounds over every finite subset below a squared momentum threshold. -/
def Low {ι : Type*} (t f : ι → ℝ) (u M : ℝ) : Prop :=
  ∀ s : Finset ι, (∀ i ∈ s, t i < u) → ∑ i ∈ s, f i ≤ M
abbrev Wave := Fin 3 → ℤ
abbrev Space := EuclideanSpace ℝ (Fin 3)
def point (a : ℝ) (k : Wave) : Space := WithLp.toLp 2 (fun i ↦ (k i : ℝ) * a)
def mesh (ℓ : ℝ) := 2 * π / ℓ
def radius (ℓ : ℝ) (k : Wave) := ‖point (mesh ℓ) k‖
def energy (ℓ : ℝ) (k : Wave) := radius ℓ k ^ 2
def plasma (r : ℝ) : ℝ := √(1 + r ^ 4)
def bog (r : ℝ) : ℝ := (plasma r - r ^ 2) ^ 2 / (4 * r ^ 2 * plasma r)
def reference (ℓ : ℝ) (k : Wave) := bog (radius ℓ k)
def boxSum (ℓ : ℝ) := (∑' k : Wave, reference ℓ k) / ℓ ^ 3
def depletionConstant : ℝ := Gamma (1 / 4) ^ 2 / (96 * π ^ (5 / 2 : ℝ))
def shellConstant := 1944 * depletionConstant
def atomicScale : ℝ := (16 * π) ^ (3 / 4 : ℝ) * (4 * π / 3) ^ (1 / 4 : ℝ)
def bandSum (ℓ u U : ℝ) :=
  (∑' k : Wave, if u ^ 2 ≤ energy ℓ k ∧ energy ℓ k < U ^ 2 then reference ℓ k else 0) / ℓ ^ 3
def stepAngle (n : ℕ) (k : Wave) (i : Fin 3) : ℝ := k i * (2 * π) / n
def slabStart (n : ℕ) : ℕ := (n + 3) / 4
def slabCost (n : ℕ) (f : Wave → ℝ) (s : Finset Wave) (i : Fin 3) (r : ℕ) : ℝ :=
  ∑ k ∈ s, f k * (1 - cos (stepAngle n k i * r + stepAngle n k 0 * slabStart n))

/-- A canonical box has an actual number of particles. -/
structure Box where
  N : ℕ
  side : ℝ
  particles : 0 < N
  side_pos : 0 < side

namespace Box
def volume (b : Box) := b.side ^ 3
def density (b : Box) := (b.N : ℝ) / b.volume
end Box
abbrev Config (N : ℕ) := Fin N → Wave
abbrev Amp (N : ℕ) := Config N → ℝ
section
variable {N : ℕ}

/-- Multiplication by the density phase on particle i in position space. -/
def kick (i : Fin N) (p : Wave) : Config N := Pi.single i p
def transfer (i j : Fin N) (p : Wave) : Config N := kick i p - kick j p
def free (ℓ : ℝ) (x : Config N) : ℝ := ∑ i, energy ℓ (x i)
def mass (ψ : Amp N) := ∑' x, ψ x ^ 2
def kinetic (ℓ : ℝ) (ψ : Amp N) := ∑' x, free ℓ x * ψ x ^ 2

/-- Fourier description of the periodic H¹ form domain. -/
def Domain (ℓ : ℝ) (ψ : Amp N) : Prop :=
  Summable (fun x ↦ ψ x ^ 2) ∧ Summable (fun x ↦ free ℓ x * ψ x ^ 2)
def Boson (ψ : Amp N) : Prop := ∀ σ : Equiv.Perm (Fin N), ∀ x, ψ (x ∘ σ) = ψ x

/-- The Fourier coefficient with no inverse-transform volume factor.
Lean's 1/0 = 0 enforces removal of the constant mode, also proved below. -/
def green (ℓ : ℝ) (p : Wave) := 1 / energy ℓ p
def corr (ψ φ : Amp N) (v : Config N) := ∑' x, ψ x * φ (x + v)

/-- Sum over ordered distinct particles at momentum transfer p. -/
def pairs (ψ φ : Amp N) (p : Wave) :=
  ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else corr ψ φ (transfer i j p)

/-- For the point kernel the prefactor combines 1/(2d), 1/V, and the 1/2
for ordered labels. Other multipliers are used to estimate regularizations. -/
def interaction (v : Wave → ℝ) (ψ φ : Amp N) :=
  (∑' p, v p * pairs ψ φ p) / (4 * (N : ℝ))
def form (ℓ : ℝ) (ψ : Amp N) :=
  kinetic ℓ ψ + interaction (green ℓ) ψ ψ

/-- Rayleigh minimum in the canonical, symmetric sector. -/
def Ground (b : Box) (ψ : Amp b.N) : Prop :=
  Domain b.side ψ ∧ Boson ψ ∧ mass ψ = 1 ∧
  ∀ φ : Amp b.N, Domain b.side φ → Boson φ → form b.side ψ * mass φ ≤ form b.side φ
def countMode (k : Wave) (x : Config N) :=
  ∑ i : Fin N, if x i = k then (1 : ℝ) else 0
def occupation (ψ : Amp N) (k : Wave) := ∑' x, countMode k x * ψ x ^ 2
def outside (ψ : Amp N) (k : Wave) := if k = 0 then 0 else occupation ψ k
def qZero (ψ : Amp N) := occupation ψ 0 / N

/-- Density Fourier operator, acting on the full labelled space. -/
def densityMode (p : Wave) (ψ : Amp N) : Amp N := fun x ↦ ∑ i, ψ (x - kick i p)
def structureFactor (p : Wave) (ψ : Amp N) := mass (densityMode p ψ) / N
def flat (N : ℕ) : Amp N := fun x ↦ if x = 0 then 1 else 0
end
def rowConstant (ℓ : ℝ) := 1 + 2 * ℓ ^ 3 * shellConstant
def smoothGreen (ℓ s : ℝ) (p : Wave) := exp (-s * energy ℓ p) * green ℓ p
open MeasureTheory
open scoped ENNReal
section
variable {N : ℕ}
abbrev State (N : ℕ) := Config N → ℂ
def realPart (ψ : State N) : Amp N := fun x ↦ (ψ x).re
def imagPart (ψ : State N) : Amp N := fun x ↦ (ψ x).im
def complexMass (ψ : State N) := mass (realPart ψ) + mass (imagPart ψ)
def complexForm (ℓ : ℝ) (ψ : State N) := form ℓ (realPart ψ) + form ℓ (imagPart ψ)
def complexQ (ψ : State N) := qZero (realPart ψ) + qZero (imagPart ψ)
def Admissible (b : Box) (ψ : State b.N) : Prop :=
  Domain b.side (realPart ψ) ∧ Domain b.side (imagPart ψ) ∧
  Boson (realPart ψ) ∧ Boson (imagPart ψ)

/-- Minimum in the entire complex symmetric sector. The Fourier matrix is real
and symmetric, so its quadratic form is the sum over the two real components. -/
def ComplexGround (b : Box) (ψ : State b.N) : Prop :=
  Admissible b ψ ∧ complexMass ψ = 1 ∧
  ∀ φ : State b.N, Admissible b φ → complexForm b.side ψ * complexMass φ ≤ complexForm b.side φ
def dot (f g : Amp N) := corr f g 0
def grad (ℓ : ℝ) (f g : Amp N) := ∑' x, free ℓ x * (f x * g x)
def shiftForm (ℓ E : ℝ) (f g : Amp N) :=
  grad ℓ f g + interaction (green ℓ) f g - E * dot f g

/-- Weak eigen-equation for the symmetric subspace, tested against H¹. -/
def Eigen (b : Box) (E : ℝ) (ψ : Amp b.N) : Prop :=
  Domain b.side ψ ∧ Boson ψ ∧ mass ψ = 1 ∧
  ∀ g, Domain b.side g → Boson g → shiftForm b.side E ψ g = 0
def reflect (f : Amp N) : Amp N := fun x ↦ f (-x)
def Parity (f : Amp N) := reflect f = f ∨ reflect f = -f

/-- Orthonormal family of true variational eigenvectors in the given box. -/
def Family (b : Box) (S : Set (Amp b.N)) : Prop :=
  (∀ f ∈ S, Eigen b (form b.side f) f) ∧ S.Pairwise fun f g ↦ dot f g = 0
def Complete (b : Box) (S : Set (Amp b.N)) : Prop := Maximal (Family b) S

/-- Atomic spectral measure with specified line positions and intensities. -/
def lines {ι : Type*} (ω c : ι → ℝ) : Measure ℝ := Measure.sum fun i ↦
  ENNReal.ofReal (c i) • Measure.dirac (ω i)

/-- Weight by transferred energy and divide by the prescribed f-sum.
No probability normalization is folded into the definition of the lines. -/
def fSum (t : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (x / t))
def gap (b : Box) (ψ g : Amp b.N) := form b.side g - form b.side ψ
def weightAt (b : Box) (ψ : Amp b.N) (p : Wave) (g : Amp b.N) :=
  dot g (densityMode p ψ) ^ 2 / (b.N : ℝ)

/-- Per-particle density spectral measure. Energy is measured from the
variational ground state. Dark states are allowed and contribute zero. -/
def response (b : Box) (ψ : Amp b.N) (p : Wave) (S : Set (Amp b.N)) :=
  lines (fun i : S ↦ gap b ψ i.val) (fun i ↦ weightAt b ψ p i.val)

/-- Twice the scalar product of two physical wave vectors. -/
def twiceDot (ℓ : ℝ) (p q : Wave) :=
  2 * ∑ a, ((p a : ℝ) * mesh ℓ) * ((q a : ℝ) * mesh ℓ)
def velocity (ℓ : ℝ) (p q : Wave) := energy ℓ p + twiceDot ℓ p q
def jet (ℓ : ℝ) (i : Fin N) (p : Wave) (f : Amp N) : Amp N :=
  fun x ↦ velocity ℓ p ((x - kick i p) i) * f (x - kick i p)
def current (ℓ : ℝ) (p : Wave) (f : Amp N) : Amp N := ∑ i, jet ℓ i p f
def currentForm (b : Box) (ψ : Amp b.N) (p : Wave) :=
  shiftForm b.side (form b.side ψ) (current b.side p ψ) (current b.side p ψ)

/-- The dimensionless L¹ deviation of the structure factor with Coulomb
weight. The zero term vanishes because the Green coefficient is zero. -/
def deviation (b : Box) (ψ : Amp b.N) :=
  (∑' q, |(structureFactor q ψ - 1) / energy b.side q|) / b.volume
def splitRadius := 1 + 12 * shellConstant
def staticConstant := 6 * shellConstant * splitRadius
def peak (ℓ : ℝ) (p : Wave) := plasma (radius ℓ p)
def targetS (ℓ : ℝ) (p : Wave) := energy ℓ p / peak ℓ p
def spread (b : Box) (ψ : Amp b.N) (p : Wave) (S : Set (Amp b.N)) :=
  ∫ x, (x - peak b.side p) ^ 2 ∂fSum (energy b.side p) (response b ψ p S)

/-- A positive spectral shift, chosen after fixing the box. -/
def level (ℓ a : ℝ) (x : Config N) := a + free ℓ x

/-- H² in Fourier coordinates. -/
def Regular (ℓ : ℝ) (f : Amp N) :=
  Summable (fun x ↦ level ℓ 1 x ^ 2 * f x ^ 2)
end
def dispersion (g t : ℝ) := √(g + t ^ 2)

/-- Self energy subtracted separately at every nonzero mode. -/
def zeroPoint (g t : ℝ) := if t = 0 then 0 else (dispersion g t - t - g / (2 * t)) / 2
def foldy (ℓ g : ℝ) := ∑' q, zeroPoint g (energy ℓ q)
def excess (b : Box) (ψ : Amp b.N) (q : Wave) :=
  (structureFactor q ψ - targetS b.side q) / energy b.side q
def slopeCost := 3 * staticConstant * shellConstant
def diffCost (d δ η : ℝ) := (η + slopeCost / d + δ ^ 2 * shellConstant) / δ
def staticCost (d δ η : ℝ) := 4 * diffCost d δ η + 2 * slopeCost / d
def dyadic (m : ℕ) := (1 / 2 : ℝ) ^ m
def trialCost (m : ℕ) :=
  (2 * shellConstant + 1) / 2 * shellConstant +
    8 * (2 * m + 1 : ℝ) * shellConstant ^ 2
def foldyError (d : ℝ) (m : ℕ) := shellConstant * dyadic m + trialCost m / d
def energyConstant :=
  shellConstant + ((2 * shellConstant + 1) / 2 * shellConstant + 8 * 13 * shellConstant ^ 2)
def staticRate := 4 * (energyConstant + slopeCost + shellConstant) + 2 * slopeCost
def variationConstant := energyConstant + 2 * (shellConstant + slopeCost)
def numberConstant := 2 * (shellConstant + staticConstant / 4 + variationConstant)
def balanceConstant := variationConstant + 2 * shellConstant * numberConstant
def SmallBox (b : Box) (P : ℝ) :=
  1 ≤ b.side ∧ 1 ≤ P ∧ P ^ 4 ≤ b.density ∧
    b.side ^ 2 / P ^ 3 ≤ 1 ∧ 4 * shellConstant * (b.side ^ 2 / P ^ 3) ≤ 1
def kineticError (P : ℝ) := balanceConstant / P ^ 3 + staticRate / P / 4
def numberError (ℓ P u : ℝ) :=
  shellConstant * u + ℓ ^ 2 * (balanceConstant / P ^ 3) + shellConstant * u +
    kineticError P / u ^ 2
def occupations {N : ℕ} (f : State N) (p : Wave) :=
  outside (realPart f) p + outside (imagPart f) p
def occupationDistance (b : Box) (ψ : State b.N) :=
  (∑' p, (1 + energy b.side p) * |occupations ψ p - reference b.side p|) / b.volume
def logWeight (d : ℝ) := (1 + log d) / d
def logConstant := shellConstant + (2 * shellConstant + 1) / 2 * shellConstant +
  8 * (3 + 2 / log 2) * shellConstant ^ 2
def responseConstant := 12 * staticConstant * shellConstant +
  16 * (logConstant + slopeCost + shellConstant)
def Bottom (b : Box) (E : ℝ) := ∀ f : Amp b.N, Domain b.side f → E * mass f ≤ form b.side f
def Minimizes (b : Box) (E : ℝ) (f : Amp b.N) :=
  Domain b.side f ∧ form b.side f = E * mass f
section
variable {N : ℕ}
def totalMomentum (x : Config N) := ∑ i, x i
end

/-- Transition intensities use the squared complex modulus in a real eigenbasis. -/
def complexResponse (b : Box) (u : State b.N) (p : Wave) (S : Set (Amp b.N)) :=
  lines (fun i : S ↦ form b.side i.val - complexForm b.side u)
    (fun i ↦ weightAt b (realPart u) p i.val + weightAt b (imagPart u) p i.val)
abbrev Axis (N : ℕ) := Fin N × Fin 3
section
variable {N : ℕ}
def component (ℓ : ℝ) (k : Config N) (i : Axis N) := (k i.1 i.2 : ℝ) * mesh ℓ
def labelKinetic (ℓ : ℝ) (k : Fin N) (f : Amp N) :=
  ∑' x, energy ℓ (x k) * f x ^ 2
def contact (f : Amp N) := ∑' p, pairs f f p
def momentum (ℓ : ℝ) (a : Axis N) (f : Amp N) : Amp N :=
  fun x ↦ component ℓ x a * f x
end
def hessianCost (b : Box) (ψ : Amp b.N) :=
  ∑ a, shiftForm b.side (form b.side ψ) (momentum b.side a ψ) (momentum b.side a ψ)
def fourthKinetic (b : Box) (ψ : Amp b.N) :=
  ∑' x, (∑ i, energy b.side (x i) ^ 2) * ψ x ^ 2
def packetCost := (32 * (1 + shellConstant)) * exp (12*π^2) + 6*π^2
def samplingCost := 256 * (1 + shellConstant)^2 * exp (12*π^2)
def hessianConstant := 8 + samplingCost + (8 + 3*(packetCost+1/2)) * (staticConstant/4)
def weight (ℓ : ℝ) (p : Wave) := 1 / (1 + energy ℓ p)
def profileW (L : ℝ) (p : Wave) := weight L p ^ 2
section
variable {N : ℕ}
def move (u : Config N) (f : Amp N) : Amp N := fun x ↦ f (x + u)
def synth (v : Fin N → Amp N) (p : Wave) : Amp N := ∑ i, move (-kick i p) (v i)
def onSites (t : Finset Wave) (u : Wave → Amp N) (i : Fin N) :=
  ∑ p ∈ t, move (kick i p) (u p)
def modeField (c : Wave → ℝ) (f : Amp N) (p : Wave) := c p • densityMode p f
def taggedField (t : Finset Wave) (c : Wave → ℝ) (f : Amp N) :=
  onSites t (modeField c f)
def fieldPower (t : Finset Wave) (c : Wave → ℝ) (f : Amp N) :=
  ∑ i, mass (taggedField t c f i)
def kineticStress (ℓ : ℝ) (p : Wave) (f g : Amp N) :=
  ∑ i : Fin N, ∑' x : Config N,
    (velocity ℓ p (x i)^2 - energy ℓ p^2) * f x * g (x + kick i p)
end
def underRadius (ℓ P : ℝ) (t : Finset Wave) := ∀ p ∈ t, energy ℓ p ≤ P^2
def fieldConstant := packetCost + 1/2 + (1 + shellConstant)
def pairConstant (P : ℝ) := (1+4*P^2)^2 * 16 * fieldConstant
def fieldRate (P : ℝ) := 1 + fieldConstant + 6*P^2
def potentialCut (P : ℝ) := shellConstant * (P+1) + staticConstant
def electricCost (P : ℝ) :=
  (pairConstant P + 16 * fieldRate P * (1+P^2)^2) * potentialCut P
def forceConstant := 2 + 780 * electricCost 2
def forceForm (b : Box) (p : Wave) (f g : Amp b.N) :=
  interaction (green b.side) (current b.side p f) g +
  interaction (green b.side) f (current b.side (-p) g)

/-- A reciprocal-space transfer window. The zero Fourier coefficient of the
Coulomb interaction is zero. The diagonal in the label sum cancels by oddness. -/
def densityForce (b : Box) (P : ℝ) (p : Wave) (ψ : Amp b.N) : Amp b.N := fun x ↦
  (∑' q, twiceDot b.side p q / (2 * energy b.side q) *
    max 0 (1 - energy b.side q / P^2) * densityMode (p-q) (densityMode q ψ) x) / b.N

/-- Matrix elements of the kinetic stress and the unsmoothed remainder of the force. -/
def shortStress (b : Box) (P : ℝ) (p : Wave) (ψ g : Amp b.N) :=
  kineticStress b.side p ψ g + forceForm b p ψ g - dot g (densityForce b P p ψ)

/-- The resolvent weight for the norm D^(1/2) (D+e)⁻¹, D = H-E. -/
def filteredWeight (e w : ℝ) := w / (w+e)^2
def stressSum (b : Box) (P : ℝ) (p : Wave) (ψ : Amp b.N) (S : Set (Amp b.N)) :=
  ∑' i : S, filteredWeight (peak b.side p) (gap b ψ i.val) * shortStress b P p ψ i.val ^ 2
section

variable {N : ℕ}

/-- One fourth of the kinetic stress, written in divergence form. -/
def longitudinalStress (ℓ : ℝ) (p : Wave) (f : Amp N) : Amp N :=
  fun x ↦ ∑ j, twiceDot ℓ p (x j)/(↑(2:ℕ) : ℝ) *
    (twiceDot ℓ p ((x - kick j p) j)/(↑(2:ℕ) : ℝ) * f (x - kick j p))

/-- The residual in the commutator, expressed entirely through the short part of the
Coulomb potential. The multiplier at zero is set to zero by the definition of green. -/
def collisionSource (b : Box) (P : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  ∑' q, green b.side q * min 1 (energy b.side q / P^2) / ((↑(4:ℕ) : ℝ)*b.N) *
    ((↑(4:ℕ) : ℝ) * (pairs z (longitudinalStress b.side p ψ) q - pairs ψ (longitudinalStress b.side (-p) z) q) +
      gap b ψ z * (pairs (current b.side p ψ) z q + pairs ψ (current b.side (-p) z) q))

/-- The spectral weight is zero on the elastic sector. -/
def collisionTerm (b : Box) (P : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  collisionSource b P p ψ z ^ 2 / gap b ψ z / (gap b ψ z + peak b.side p)^2
def collisionSum (b : Box) (P : ℝ) (p : Wave) (ψ : Amp b.N) (S : Set (Amp b.N)) :=
  ∑' i : S, collisionTerm b P p ψ i.val
def coreConstant :=
  (↑(128:ℕ) : ℝ) * ((↑(20:ℕ) : ℝ) * hessianConstant + staticConstant +
    electricCost (↑(2:ℕ) : ℝ)/(↑(4:ℕ) : ℝ)) + (↑(2:ℕ) : ℝ) * forceConstant
end
section

variable {N : ℕ}
def boxHaar (N : ℕ) : Measure (UnitAddTorus (Axis N)) :=
  Measure.pi fun _ ↦ AddCircle.haarAddCircle
def represents (u : State N) (F : UnitAddTorus (Axis N) → ℂ) :=
  MemLp F (↑(2:ℕ):ℝ≥0∞) (boxHaar N) ∧ ∀ k : Config N, u k =
    ∫ X, (∏ a : Axis N, fourier (-k a.1 a.2) (X a)) * F X ∂boxHaar N
def inBall (ℓ : ℝ) : Set (UnitAddTorus (Fin 3)) :=
  (fun y : Space ↦ fun a ↦ ((y a / ℓ : ℝ) : UnitAddCircle)) ''
    Metric.closedBall 0 (1 / ((↑(8:ℕ):ℝ) * π))
def hits (ℓ : ℝ) (z : UnitAddTorus (Fin 3)) (X : UnitAddTorus (Axis N)) :=
  ∑ i : Fin N, (inBall ℓ).indicator (fun _ ↦ (1:ℝ)) (fun a ↦ X (i,a) - z a)
def restrictedTo (I : Finset (Fin N)) (A : Set (UnitAddTorus (Axis N))) :=
  ∀ X Y : UnitAddTorus (Axis N), (∀ i ∈ I, ∀ a, X (i,a) = Y (i,a)) → (X ∈ A ↔ Y ∈ A)
def separation (ℓ : ℝ) (i j : Fin N) (X : UnitAddTorus (Axis N)) :=
  ℓ * ‖(WithLp.toLp (↑(2:ℕ):ℝ≥0∞) (fun a ↦ X (i,a) - X (j,a)) : PiLp (↑(2:ℕ):ℝ≥0∞) fun _ : Fin 3 ↦ UnitAddCircle)‖
def pointPotential (b : Box) (G : UnitAddTorus (Fin 3) → ℝ) (X : UnitAddTorus (Axis b.N)) :=
  ((↑(4:ℕ):ℝ)*b.density)⁻¹ *
    ∑ i : Fin b.N, ∑ j ∈ univ.erase i, G (fun a ↦ X (i,a) - X (j,a))
def siteDelta (x y : UnitAddTorus (Fin 3)) := x - y
end
section

variable {N : ℕ}
def cellDiv (ℓ : ℝ) := 128 * ⌈ℓ⌉₊
abbrev CellIndex (ℓ : ℝ) := Fin 3 → Fin (cellDiv ℓ)
def cellPoint {ℓ : ℝ} (j : CellIndex ℓ) : UnitAddTorus (Fin 3) :=
  fun a ↦ (((j a).val / (cellDiv ℓ : ℝ) : ℝ) : UnitAddCircle)
def meanAt (F : UnitAddTorus (Axis N) → ℂ) (H : UnitAddTorus (Axis N) → ℝ) :=
  ∫ X, H X * ‖F X‖^2 ∂boxHaar N
def finiteWave (s : Finset (Config N)) (c : Config N → ℝ) (X : UnitAddTorus (Axis N)) :=
  ∑ q ∈ s, (c q : ℂ) * ∏ i : Axis N, fourier (-q i.1 i.2) (X i)
def testEnergy (ℓ : ℝ) (s : Finset (Config N)) (c : Config N → ℝ)
    (X : UnitAddTorus (Axis N)) :=
  ∑ i : Axis N, ‖finiteWave s (fun q ↦ c q * component ℓ q i) X‖^2
def annulusLoad (b : Box) (δ R : ℝ) (X : UnitAddTorus (Axis b.N)) :=
  ∑ i : Fin b.N, ((∑ j ∈ univ.erase i, (Set.Ioc δ R).indicator
    (fun r ↦ (r^2)⁻¹) (separation b.side i j X)) / b.density)^2
def radialWeight (χ : ℝ → ℝ) (ℓ R : ℝ) (q : Wave) :=
  if q = 0 then 0 else (∫ x : Space, cos (∑ i, x i * (point (mesh ℓ) q) i) *
    (χ (R⁻¹ * ‖x‖) / ‖x‖)) / ((↑(4:ℕ):ℝ)*π)
def radialLine (χ : ℝ → ℝ) (b : Box) (R : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  ∑' q, radialWeight χ b.side R q / ((↑(4:ℕ):ℝ)*b.N) *
    ((↑(4:ℕ):ℝ) * (pairs z (longitudinalStress b.side p ψ) q -
      pairs ψ (longitudinalStress b.side (-p) z) q) + gap b ψ z *
        (pairs (current b.side p ψ) z q + pairs ψ (current b.side (-p) z) q))
def radialCost (χ : ℝ → ℝ) (b : Box) (R : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  radialLine χ b R p ψ z ^ 2 / gap b ψ z / (gap b ψ z + peak b.side p)^2
end
section

open Real MeasureTheory
open scoped ENNReal
def imageRadius (ℓ : ℝ) (z : UnitAddTorus (Fin 3)) :=
  ℓ * ‖(WithLp.toLp (↑(2:ℕ):ℝ≥0∞) z : PiLp (↑(2:ℕ):ℝ≥0∞) fun _ : Fin 3 ↦ UnitAddCircle)‖
def shortLoad (b : Box) (R : ℝ) (i : Fin b.N) (X : UnitAddTorus (Axis b.N)) :=
  (∑ j ∈ univ.erase i, (Set.Ioc 0 R).indicator
    (fun r ↦ r / r^2) (separation b.side i j X)) / b.density
def velocityWeight (b : Box) (R : ℝ)
    (D : Axis b.N → UnitAddTorus (Axis b.N) → ℂ) (j : Axis b.N) (X : UnitAddTorus (Axis b.N)) :=
  shortLoad b R j.1 X ^ 2 * ‖D j X‖^2
end
section

variable {N : ℕ}
def disjointRegions (ℓ R : ℝ) (t : Finset (UnitAddTorus (Fin 3))) :=
  ∀ x ∈ t, ∀ y ∈ t, x ≠ y → (↑(2:ℕ):ℝ) * R < imageRadius ℓ (siteDelta x y)
def particleCount (ℓ R : ℝ) (t : Finset (UnitAddTorus (Fin 3)))
    (X : UnitAddTorus (Axis N)) : ℝ :=
  ∑ z ∈ t, ∑ i : Fin N, if imageRadius ℓ (siteDelta (fun a ↦ X (i,a)) z) ≤ R then (1:ℝ) else 0
end
section
variable {ι : Type*} {n b t : ι → ℝ} {u V d N q B X Y K : ℝ}

/-- Transfer of kinetic and low momentum estimates to the finite-volume
depletion error and full weighted norm. -/
theorem infrared_depletion (hn : ∀ i, 0 ≤ n i) (hb : ∀ i, 0 ≤ b i)
    (ht : ∀ i, 0 ≤ t i) (hu : 0 < u) (hV : 0 < V) (hN : N = d * V)
    (hnum : HasSum n (N * (1 - q))) (href : HasSum b (V * B))
    (hX : Low t n u (V * X)) (hY : Low t b u (V * Y))
    (hK : ∀ s : Finset ι, ∑ i ∈ s, t i * |n i - b i| ≤ V * K) :
    |d * (1 - q) - B| ≤ X + Y + K / u ∧
    (∀ s : Finset ι, ∑ i ∈ s, (1 + t i) * |n i - b i| ≤
      V * (X + Y + K / u + K)) := by
  sorry
end

/-- Equality with the original expression away from the omitted zero mode. -/
theorem bog_eq {r : ℝ} (hr : r ≠ 0) :
    bog r = ((r ^ 2 + 1 / (2 * r ^ 2)) / plasma r - 1) / 2 := by sorry

theorem reference_weighted_summable {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Summable (fun k ↦ (1 + energy ℓ k) * reference ℓ k) := by sorry

theorem boxSum_limit : Tendsto boxSum atTop (𝓝 depletionConstant) := by sorry

theorem band_error {ℓ u : ℝ} (hℓ : 0 < ℓ) (hu : 0 < u) {U : ℝ} (hU : 0 < U) :
    |bandSum ℓ u U - boxSum ℓ| ≤ shellConstant * u + shellConstant / U := by sorry

theorem joint_band_limit {ι : Type*} {l : Filter ι} {L lo hi : ι → ℝ}
    (hL : Tendsto L l atTop) (hl : Tendsto lo l (𝓝 0)) (hlp : ∀ᶠ i in l, 0 < lo i)
    (hh : Tendsto hi l atTop) :
    Tendsto (fun i ↦ bandSum (L i) (lo i) (hi i)) l (𝓝 depletionConstant) := by sorry

theorem atomic_conversion {d ρ rs k : ℝ} (hk : 0 < k) (hrs : 0 < rs)
    (hd : d = k / (16 * π)) (hpl : k ^ 4 = 16 * π * ρ) (hr : 4 * π * ρ * rs ^ 3 = 3) :
    depletionConstant / d = atomicScale * depletionConstant * rs ^ (3 / 4 : ℝ) := by sorry

theorem slab_detection {n : ℕ} {f : Wave → ℝ} {s : Finset Wave}
    (hn : 96 ≤ n) (hf : ∀ k ∈ s, 0 ≤ f k)
    (hk : ∀ k ∈ s, ∃ i, k i ≠ 0 ∧ |k i| < (n : ℤ)) {C : ℝ}
    (h : ∀ i r, r ≤ n / 24 → slabCost n f s i r ≤ C) :
    ∑ k ∈ s, f k ≤ 12288 * C := by sorry

theorem green_poisson {ℓ : ℝ} (hℓ : 0 < ℓ) (p : Wave) :
    energy ℓ p * green ℓ p = 1 - if p = 0 then 1 else 0 := by sorry
section
variable {N : ℕ} {ℓ : ℝ} {ψ φ : Amp N}
theorem point_heat_limit (hℓ : 0 < ℓ) (hψ : Domain ℓ ψ) (hφ : Domain ℓ φ) :
    Tendsto (fun s ↦ interaction (smoothGreen ℓ s) ψ φ) (𝓝[≥] 0)
      (𝓝 (interaction (green ℓ) ψ φ)) := by sorry

theorem coulomb_identity (hℓ : 0 < ℓ) (hψ : Domain ℓ ψ) (hN : 0 < (N : ℝ))
    (hn : mass ψ = 1) :
    Summable (fun p ↦ |(structureFactor p ψ - 1) / energy ℓ p|) ∧
      interaction (green ℓ) ψ ψ = (∑' p, (structureFactor p ψ - 1) / energy ℓ p) / 4 := by sorry
end
theorem ground_exists (b : Box) : ∃ ψ, Ground b ψ := by sorry

theorem complex_ground_exists (b : Box) : ∃ ψ, ComplexGround b ψ := by sorry

theorem canonical_response (b : Box) : ∃ ψ S, Ground b ψ ∧ Parity ψ ∧ Complete b S ∧
    ∀ p : Wave, p ≠ 0 →
      response b ψ p S (Set.Iio 0) = 0 ∧
      response b ψ p S Set.univ = ENNReal.ofReal (structureFactor p ψ) ∧
      Integrable (fun x ↦ x) (response b ψ p S) ∧
      (∫ x, x ∂response b ψ p S) = energy b.side p ∧
      IsProbabilityMeasure (fSum (energy b.side p) (response b ψ p S)) := by sorry

theorem subcritical_bec {ι : Type*} {l : Filter ι} {B : ι → Box}
    {z : (i : ι) → State (B i).N} (h : ∀ i, ComplexGround (B i) (z i))
    (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hL : Tendsto (fun i ↦ (B i).side ^ 2 / (B i).density) l (𝓝 0)) :
    Tendsto (fun i ↦ complexQ (z i)) l (𝓝 1) := by sorry
section
variable {b : Box} {ψ : Amp b.N} {S T : Set (Amp b.N)} {p : Wave} {E : ℝ}
theorem Eigen.regular (h : Eigen b E ψ) : Regular b.side ψ := by sorry

theorem response_invariant {ψ : Amp b.N} (h : Ground b ψ) (hc : Complete b S)
    (ht : Complete b T) (p : Wave) : response b ψ p S = response b ψ p T := by sorry

theorem fSum_second (h : Ground b ψ) (hc : Complete b S) (p : Wave) :
    Integrable (fun x ↦ x ^ 2) (fSum (energy b.side p) (response b ψ p S)) ∧
    (∫ x, x ^ 2 ∂fSum (energy b.side p) (response b ψ p S)) =
      currentForm b ψ p / b.N / energy b.side p := by sorry

theorem third_upper (h : Ground b ψ) (hp : p ≠ 0) :
    currentForm b ψ p + currentForm b ψ (-p) ≤
    2 * b.N * energy b.side p *
      (energy b.side p ^ 2 + 1 - 1 / b.N + 6 * energy b.side p * deviation b ψ / b.density) := by sorry

theorem deviation_bound (h : Ground b ψ) (hd : 1 ≤ b.density) :
    deviation b ψ ≤ staticConstant := by sorry

theorem finite_bec {z : State b.N} (h : ComplexGround b z) (hd : 1 ≤ b.density) :
    1 - complexQ z ≤ staticConstant / (16 * π ^ 2) * (b.side ^ 2 / b.density) := by sorry

theorem spread_pair_bound (h : Ground b ψ) (hc : Complete b S) (hp : p ≠ 0)
    (hd : 1 ≤ b.density) :
    energy b.side p * (spread b ψ p S + spread b ψ (-p) S) ≤
      12 * energy b.side p ^ 2 * staticConstant / b.density -
        2 * energy b.side p / b.N +
        4 * peak b.side p ^ 3 * (structureFactor p ψ - targetS b.side p) := by sorry
end
section
variable {b : Box} {ψ : Amp b.N} {S : Set (Amp b.N)} {δ : ℝ}
theorem foldy_lower (h : Ground b ψ) (hd : 1 ≤ b.density) :
    foldy b.side 1 - b.volume * slopeCost / b.density ≤ form b.side ψ := by sorry

theorem foldy_upper (h : Ground b ψ) (hℓ : 1 ≤ b.side) (m : ℕ) :
    form b.side ψ ≤ foldy b.side 1 + b.volume * foldyError b.density m := by sorry

theorem uniform_static (h : Ground b ψ) (hℓ : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (m : ℕ) (hl : 0 < δ) (hu : δ ≤ 1) :
    (∑' p, |excess b ψ p|) / b.volume ≤ staticCost b.density δ (foldyError b.density m) := by sorry

theorem spread_rate (h : Ground b ψ) (hc : Complete b S)
    (hℓ : 1 ≤ b.side) (hd : 1 ≤ b.density) :
    (∑' q, spread b ψ q S / peak b.side q ^ 3) / b.volume ≤
      responseConstant * √(logWeight b.density) := by sorry
end
section
variable {ε : ℝ}
theorem static_and_spread_small (he : 0 < ε) :
    ∃ D : ℝ, ∀ b : Box, 1 ≤ b.side → D ≤ b.density →
      ∀ ψ : Amp b.N, Ground b ψ →
        (∑' p, |excess b ψ p|) / b.volume < ε ∧
        ∀ S, Complete b S → (∑' p, spread b ψ p S / peak b.side p ^ 3) / b.volume < ε := by sorry
end
section
variable {b : Box} {ψ : Amp b.N} {S : Set (Amp b.N)} {p : Wave} {ε : ℝ}
theorem window_rate (h : Ground b ψ) (hr : Parity ψ) (hc : Complete b S)
    (hℓ : 1 ≤ b.side) (hd : 1 ≤ b.density) (hp : p ≠ 0) (he : 0 < ε) :
    IsProbabilityMeasure (fSum (energy b.side p) (response b ψ p S)) ∧
    (fSum (energy b.side p) (response b ψ p S)).real {x | ε ≤ |x - peak b.side p|} ≤
      responseConstant * peak b.side p ^ 3 * b.volume * √(logWeight b.density) / ε ^ 2 := by sorry
end
section
variable {ε : ℝ}
theorem window_limit {ι : Type*} {l : Filter ι} {B : ι → Box}
    {f : (i : ι) → Amp (B i).N} {T : (i : ι) → Set (Amp (B i).N)} {k : ι → Wave}
    (h : ∀ i, Ground (B i) (f i)) (hr : ∀ i, Parity (f i))
    (hc : ∀ i, Complete (B i) (T i)) (hk : ∀ i, k i ≠ 0)
    (hℓ : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hv : Tendsto (fun i ↦ (B i).volume ^ 2 * logWeight (B i).density) l (𝓝 0))
    {K : ℝ} (hK : ∀ᶠ i in l, energy (B i).side (k i) ≤ K) (he : 0 < ε) :
    Tendsto (fun i ↦ (fSum (energy (B i).side (k i)) (response (B i) (f i) (k i) (T i))).real
      {x | ε ≤ |x - peak (B i).side (k i)|}) l (𝓝 0) := by sorry
end
section
variable {b : Box} {ψ : State b.N} {P u : ℝ}
theorem finite_depletion (h : ComplexGround b ψ) (hs : SmallBox b P) (hu : 0 < u) :
    b.density * (1 - complexQ ψ) ≤ numberConstant ∧
    |b.density * (1 - complexQ ψ) - boxSum b.side| ≤ numberError b.side P u := by sorry
end
theorem finite_distance {b : Box} {ψ : State b.N} {P u : ℝ}
    (h : ComplexGround b ψ) (hs : SmallBox b P) (hu : 0 < u) :
    Summable (fun p ↦ (1 + energy b.side p) * |occupations ψ p - reference b.side p|) ∧
      occupationDistance b ψ ≤ numberError b.side P u + kineticError P := by sorry
section
variable {ι : Type*} {l : Filter ι} {B : ι → Box} {ψ : (i : ι) → State (B i).N}
theorem mesoscopic_errors (h : ∀ i, ComplexGround (B i) (ψ i))
    (hs : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hv : Tendsto (fun i ↦ (B i).side ^ 2 / (B i).density ^ (3/4 : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ (B i).density * (1 - complexQ (ψ i)) - boxSum (B i).side) l (𝓝 0) ∧
    Tendsto (fun i ↦ occupationDistance (B i) (ψ i)) l (𝓝 0) := by sorry

theorem mesoscopic_coefficient (h : ∀ i, ComplexGround (B i) (ψ i))
    (hℓ : Tendsto (fun i ↦ (B i).side) l atTop) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hv : Tendsto (fun i ↦ (B i).side ^ 2 / (B i).density ^ (3/4 : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ (B i).density * (1 - complexQ (ψ i))) l (𝓝 depletionConstant) := by sorry
end
section
variable {b : Box} {ψ : Amp b.N}
theorem Ground.bottom (h : Ground b ψ) : Bottom b (form b.side ψ) := by sorry

theorem Ground.stationary (h : Ground b ψ) {g : Amp b.N} (hg : Domain b.side g) :
    shiftForm b.side (form b.side ψ) ψ g = 0 := by sorry

theorem Ground.even (h : Ground b ψ) : reflect ψ = ψ := by sorry

theorem Ground.vacuum (h : Ground b ψ) : ψ 0 ≠ 0 := by sorry

theorem Ground.only_sign (h : Ground b ψ) {φ : Amp b.N} (hg : Ground b φ) :
    φ = ψ ∨ φ = -ψ := by sorry
end
section
variable {b : Box} {ψ : Amp b.N}
theorem Ground.rest (h : Ground b ψ) (x : Config b.N) (hx : totalMomentum x ≠ 0) : ψ x = 0 := by sorry

theorem Ground.no_elastic (h : Ground b ψ) {p : Wave} (hp : p ≠ 0) :
    dot ψ (densityMode p ψ) = 0 := by sorry
end
section
variable {b : Box} {ψ : Amp b.N} {u : State b.N}
theorem ComplexGround.phase (hu : ComplexGround b u) (h : Ground b ψ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, u x = z * (ψ x : ℂ) := by sorry

theorem ComplexGround.q_eq (hu : ComplexGround b u) (h : Ground b ψ) :
    complexQ u = qZero ψ := by sorry
end
section
variable {b : Box} {u v : State b.N} {S T : Set (Amp b.N)} {p : Wave} {ε : ℝ}
theorem complex_response_invariant (hu : ComplexGround b u) (hv : ComplexGround b v)
    (hc : Complete b S) (ht : Complete b T) (p : Wave) :
    complexResponse b u p S = complexResponse b v p T := by sorry

theorem one_sided_fsum (hu : ComplexGround b u) (hc : Complete b S) (hp : p ≠ 0) :
    complexResponse b u p S (Set.Iic 0) = 0 ∧
    Integrable (fun x ↦ x) (complexResponse b u p S) ∧
    (∫ x, x ∂complexResponse b u p S) = energy b.side p ∧
    IsProbabilityMeasure (fSum (energy b.side p) (complexResponse b u p S)) := by sorry

theorem complex_window_rate (hu : ComplexGround b u) (hc : Complete b S)
    (hℓ : 1 ≤ b.side) (hd : 1 ≤ b.density) (hp : p ≠ 0) (he : 0 < ε) :
    (fSum (energy b.side p) (complexResponse b u p S)).real {x | ε ≤ |x - peak b.side p|} ≤
      responseConstant * peak b.side p ^ 3 * b.volume * Real.sqrt (logWeight b.density) / ε ^ 2 := by sorry

theorem complex_window_limit {ι : Type*} {l : Filter ι} {B : ι → Box}
    {f : (i : ι) → State (B i).N} {U : (i : ι) → Set (Amp (B i).N)} {k : ι → Wave}
    (h : ∀ i, ComplexGround (B i) (f i))
    (hc : ∀ i, Complete (B i) (U i)) (hk : ∀ i, k i ≠ 0)
    (hℓ : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hv : Tendsto (fun i ↦ (B i).volume ^ 2 * logWeight (B i).density) l (𝓝 0))
    {K : ℝ} (hK : ∀ᶠ i in l, energy (B i).side (k i) ≤ K) (he : 0 < ε) :
    Tendsto (fun i ↦ (fSum (energy (B i).side (k i))
      (complexResponse (B i) (f i) (k i) (U i))).real
      {x | ε ≤ |x - peak (B i).side (k i)|}) l (𝓝 0) := by sorry
end

/- One labelled particle, with no symmetry assumption on the test state. -/
section
variable {b : Box} {f ψ : Amp b.N}
theorem Ground.label_bound (h : Ground b ψ) (hl : 1 ≤ b.side) (hf : Domain b.side f) (k : Fin b.N) :
    labelKinetic b.side k f ≤ shiftForm b.side (form b.side ψ) f f + (packetCost + 1/2) * mass f := by sorry
end
section
variable {N : ℕ} {ℓ : ℝ} {f : Amp N}
theorem Regular.contact_nonneg (hℓ : 0 < ℓ) (hf : Regular ℓ f) :
    0 ≤ contact f := by sorry
end
section
variable {b : Box} {ψ : Amp b.N}
theorem hessian_formula (h : Ground b ψ) :
    hessianCost b ψ = ((b.N : ℝ) * (b.N - 1) - contact ψ) / (4 * b.N) := by sorry

theorem hessian_bounds (h : Ground b ψ) :
    0 ≤ hessianCost b ψ ∧ hessianCost b ψ ≤ ((b.N : ℝ) - 1) / 4 := by sorry

theorem fourth_bound (h : Ground b ψ) (hl : 1 ≤ b.side) :
    fourthKinetic b ψ ≤ hessianCost b ψ + (packetCost + 1/2) * kinetic b.side ψ := by sorry
end

/- For d ≥ 1 take R = d^(1/7). No dependence on the size of the box. -/
section
variable {b : Box} {f : Amp b.N} {R : ℝ}
theorem contact_regular_bound {ε : ℝ} (hf : Regular b.side f) (hl : 1 ≤ b.side)
    (hr : 1 ≤ R) (he : 0 < ε) :
    ((1-2*ε) * (b.N:ℝ)^2 - b.N * (samplingCost * (R*b.side)^3)) * mass f ≤
    contact f + (b.N:ℝ)/ε * (32/R^2 * kinetic b.side f + 8/R^4 * fourthKinetic b f) := by sorry

theorem uniform_hessian (h : Ground b f) (hl : 1 ≤ b.side) (hr : 1 ≤ R)
    (hd : R^7 ≤ b.density) :
    hessianCost b f + fourthKinetic b f ≤ hessianConstant * (b.N:ℝ) / R^4 := by sorry

theorem contact_deficit (h : Ground b f) (hl : 1 ≤ b.side) (hr : 1 ≤ R)
    (hd : R^7 ≤ b.density) :
    0 ≤ ((b.N:ℝ)*(b.N - 1) - contact f) / (b.N:ℝ)^2 ∧
    ((b.N:ℝ)*(b.N - 1) - contact f) / (b.N:ℝ)^2 ≤ 4 * hessianConstant / R^4 := by sorry
end

/- Volume-uniform sampling of a family of labelled test vectors. -/
section
variable {b : Box} {E : ℝ}
theorem Bottom.synth_bound (h : Bottom b E) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    {v : Fin b.N → Amp b.N} (hv : ∀ i, Domain b.side (v i)) :
    Summable (fun p ↦ profileW b.side p * mass (synth v p)) ∧
    (∑' p, profileW b.side p * mass (synth v p)) ≤ 16 * b.N *
      ∑ i, (shiftForm b.side E (v i) (v i) + fieldConstant * mass (v i)) := by sorry
end
section
variable {b : Box} {ψ : Amp b.N} {P : ℝ} {c : Wave → ℝ} {t : Finset Wave}
theorem Ground.electric (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (hP : 0 < P) (hc : ∀ p ∈ t, c p^2 ≤ green b.side p) :
    fieldPower t c ψ ≤ (b.N:ℝ)^2 * b.volume * electricCost P := by sorry
end
section
variable {b : Box} {ψ : Amp b.N} {S : Set (Amp b.N)}
theorem Ground.acceleration_line (h : Ground b ψ) (hc : Family b S)
    (p : Wave) (i : S) :
    (gap b ψ i.val ^ 2 - peak b.side p ^ 2) * dot i.val (densityMode p ψ) =
    kineticStress b.side p ψ i.val + forceForm b p ψ i.val - dot i.val (densityMode p ψ) := by sorry
end
section
variable {b : Box} {ψ g : Amp b.N} {P : ℝ} {p : Wave} {S : Set (Amp b.N)}
theorem densityForce_limit (hf : Regular b.side ψ) (hg : Domain b.side g) (p : Wave) :
    Tendsto (fun P ↦ dot g (densityForce b P p ψ)) atTop (𝓝 (forceForm b p ψ g)) := by sorry

theorem force_approximation (h : Ground b ψ) (hl : 1 ≤ b.side) (hp : p ≠ 0)
    (hP : 1 ≤ P) (hd : P^11 ≤ b.density) (hu : energy b.side p ≤ P^2) :
    let f := densityForce b P p ψ - densityMode p ψ
    Domain b.side f ∧ Boson f ∧
    shiftForm b.side (form b.side ψ) f f ≤
      b.N * energy b.side p * (peak b.side p ^ 2 * (forceConstant / P^4)) := by sorry

theorem spread_residual (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hp : p ≠ 0) (hP : 1 ≤ P) (hd : P^11 ≤ b.density) (hu : energy b.side p ≤ P^2) :
    Summable (fun i : S ↦ filteredWeight (peak b.side p) (gap b ψ i.val) *
      shortStress b P p ψ i.val ^ 2) ∧
    spread b ψ p S ≤ 2 * stressSum b P p ψ S / (b.N * energy b.side p) +
      2 * forceConstant / P^4 := by sorry
end

/- Unrestricted box size. Only the side of the error shown here is controlled. -/
section
variable {b : Box} {f : State b.N} {P u : ℝ}
theorem lower_all_boxes (hf : ComplexGround b f) (hl : 1 ≤ b.side)
    (hP : 1 ≤ P) (hd : P^4 ≤ b.density) (hu : 0 < u) :
    boxSum b.side - b.density * (1 - complexQ f) ≤
      shellConstant * u + kineticError P / u^2 := by sorry
end
section
variable {ι : Type*} {l : Filter ι} {B : ι → Box} {f : (i : ι) → State (B i).N}
theorem one_sided_depletion (h : ∀ i, ComplexGround (B i) (f i))
    (hs : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop) :
    Tendsto (fun i ↦ max 0 (boxSum (B i).side - (B i).density * (1 - complexQ (f i))))
      l (𝓝 0) := by sorry

theorem coefficient_lower (h : ∀ i, ComplexGround (B i) (f i))
    (hℓ : Tendsto (fun i ↦ (B i).side) l atTop) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, depletionConstant - ε < (B i).density * (1 - complexQ (f i)) := by sorry

theorem occupation_of_depletion (h : ∀ i, ComplexGround (B i) (f i))
    (hs : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hu : Tendsto (fun i ↦ max 0 ((B i).density * (1 - complexQ (f i)) -
      boxSum (B i).side)) l (𝓝 0)) :
    Tendsto (fun i ↦ occupationDistance (B i) (f i)) l (𝓝 0) := by sorry
end

/- Local one-particle kernel for arbitrary bounded physical displacements. -/
theorem local_one_body {ι : Type*} {l : Filter ι} {B : ι → Box}
    {u : (i : ι) → State (B i).N} {y : ι → Space} {L : ℝ}
    (h : ∀ i, ComplexGround (B i) (u i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hy : ∀ᶠ i in l, ‖y i‖ ≤ L) :
    Tendsto (fun i ↦ (∑' p, (1 - Real.cos (inner ℝ (y i) (point (mesh (B i).side) p))) *
      (occupations (u i) p - reference (B i).side p)) / (B i).volume) l (𝓝 0) := by sorry

/- The regular part has a volume-independent error. The short-potential term is retained. -/
section
variable {b : Box} {ψ : Amp b.N} {S : Set (Amp b.N)} {p : Wave} {P : ℝ}
theorem collision_bound (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hp : p ≠ 0) (hP : 1 ≤ P) (hd : P^11 ≤ b.density) (hu : energy b.side p ≤ P^2) :
    Summable (fun i : S ↦ collisionTerm b P p ψ i.val) ∧
    spread b ψ p S ≤ 4 * collisionSum b P p ψ S / (b.N * energy b.side p) +
      coreConstant / P^4 := by sorry
end

/- Ground-state position law and a physical ball of radius 1/(8π). -/
theorem canonical_position {b : Box} {u : State b.N} (h : ComplexGround b u) :
    (∃ F, represents u F) ∧ ∀ F, represents u F → (∫ X, ‖F X‖^2 ∂boxHaar b.N) = 1 := by sorry

theorem uniform_marginal :
    ∃ C : ℕ → ℝ, ∀ (b : Box) (u : State b.N) (F : UnitAddTorus (Axis b.N) → ℂ),
      1 ≤ b.side → 1 ≤ b.density → ComplexGround b u → represents u F →
      ∀ I : Finset (Fin b.N), ∀ A, MeasurableSet A → restrictedTo I A →
        (∫ X in A, ‖F X‖^2 ∂boxHaar b.N) ≤ C I.card * (boxHaar b.N).real A := by sorry

theorem uniform_crowding :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box) (u : State b.N) (F : UnitAddTorus (Axis b.N) → ℂ),
      1 ≤ b.side → 1 ≤ b.density → ComplexGround b u → represents u F →
      ∀ (n : ℕ) (z : UnitAddTorus (Fin 3)),
        (∫ X in {X | C * (b.density+n+1) ≤ hits b.side z X}, ‖F X‖^2 ∂boxHaar b.N) ≤
          (1/2:ℝ)^(2*n+4) := by sorry

/- Uniform estimates on subsets of the grid and on nearby charges. -/
theorem simultaneous_crowding :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box) (u : State b.N) (F : UnitAddTorus (Axis b.N) → ℂ),
      1 ≤ b.side → 1 ≤ b.density → ComplexGround b u → represents u F →
      ∀ (s : Finset (CellIndex b.side)) (n : ℕ),
        (∫ X in {X | C * (b.density * (s.card+1 : ℝ) + n + 1) ≤
          ∑ j ∈ s, hits b.side (cellPoint j) X}, ‖F X‖^2 ∂boxHaar b.N) ≤ (1/2:ℝ)^(2*n+4) := by sorry

theorem local_square_form :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box) (u : State b.N) (F : UnitAddTorus (Axis b.N) → ℂ),
      1 ≤ b.side → 1 ≤ b.density → ComplexGround b u → represents u F →
      ∀ (s : Finset (CellIndex b.side)) (t : Finset (Config b.N)) (c : Config b.N → ℝ),
        meanAt F (fun X ↦ (∑ j ∈ s, hits b.side (cellPoint j) X ^ 2) * ‖finiteWave t c X‖^2) ≤
          C * b.density * (meanAt F (testEnergy b.side t c) +
            b.density * s.card * meanAt F (fun X ↦ ‖finiteWave t c X‖^2)) := by sorry

theorem uniform_annulus :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (b : Box) (u : State b.N) (F : UnitAddTorus (Axis b.N) → ℂ),
      1 ≤ b.side → 1 ≤ b.density → ComplexGround b u → represents u F →
      ∀ δ R : ℝ, 0 < δ → δ < R → R < b.side/2 →
        Integrable (annulusLoad b δ R) ((boxHaar b.N).withDensity
          (fun X ↦ ENNReal.ofReal (‖F X‖^2))) ∧
        meanAt F (annulusLoad b δ R) ≤ b.N *
          (C * (4*π*(δ⁻¹-R⁻¹)) / b.density + D * (4*π*(R-δ))^2) := by sorry
open scoped ContDiff

/- Only the short physical Coulomb kernel enters the remaining spectral sum. -/
theorem physical_residual :
    ∃ (χ : ℝ → ℝ) (A B : ℝ) (C : ℝ → ℝ → ℝ),
      ContDiff ℝ ∞ χ ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r, |r| ≤ 1/2 → χ r = 1) ∧
      (∀ r, 1 ≤ |r| → χ r = 0) ∧ 0 < A ∧ 0 ≤ B ∧ (∀ R M, 0 < C R M) ∧
      ∀ (b : Box) (ψ : Amp b.N) (S : Set (Amp b.N)) (p : Wave) (R P M : ℝ),
        Ground b ψ → Complete b S → 1 ≤ b.side → p ≠ 0 → 0 < R → R < b.side/2 →
        1 ≤ P → P^11 ≤ b.density → energy b.side p ≤ M → M ≤ P^2 →
        Summable (fun i : S ↦ radialCost χ b R p ψ i.val) ∧
        spread b ψ p S ≤ 4 * ((∑' i : S, radialCost χ b R p ψ i.val) / (b.N * energy b.side p) +
          (A / P^4 + C R M / b.density + B * R^4)) := by sorry

/- The neutral point equation and a short-range velocity estimate. -/
theorem canonical_point_equation (b : Box) :
    ∃ G H : UnitAddTorus (Fin 3) → ℝ, Continuous H ∧
      MemLp (fun z ↦ (G z:ℂ)) 2 (Measure.pi fun _ ↦ AddCircle.haarAddCircle) ∧
      (∀ q : Wave, (∫ z : UnitAddTorus (Fin 3),
        (∏ a, fourier (-q a) (z a)) * (G z:ℂ) ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle)) =
        ((green b.side q / b.volume:ℝ):ℂ)) ∧
      (∀ z, imageRadius b.side z ≤ b.side/8 →
        G z = 1/(4*π*imageRadius b.side z) + H z) ∧
      ∀ u : State b.N, ComplexGround b u →
        ∃ F L, represents u F ∧ represents (fun k ↦ free b.side k * u k) L ∧
          ∀ᵐ X ∂boxHaar b.N, L X + pointPotential b G X * F X = complexForm b.side u * F X := by sorry

theorem uniform_velocity :
    ∃ C : ℝ → ℝ, (∀ R, 0 < C R) ∧
      ∀ (b : Box) (u : State b.N) (R P : ℝ), ComplexGround b u → 1 ≤ b.side →
        0 < R → R < b.side/2 → 1 ≤ P → P^7 ≤ b.density →
        ∃ D : Axis b.N → UnitAddTorus (Axis b.N) → ℂ,
          (∀ j, represents (fun k ↦ component b.side k j * u k) (D j)) ∧
          (∀ j, Integrable (velocityWeight b R D j) (boxHaar b.N)) ∧
          (∑ j, ∫ X, velocityWeight b R D j X ∂boxHaar b.N) ≤ b.N * C R / P^2 := by sorry

/- Concentration with unrestricted volume growth and no infrared cutoff. -/
theorem longitudinal_concentration (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, ∀ b : Box, 1 ≤ b.side → D ≤ b.density →
      ∀ u : State b.N, ComplexGround b u → ∀ S, Complete b S →
        ∀ p, p ≠ 0 → energy b.side p ≤ M →
          IsProbabilityMeasure (fSum (energy b.side p) (complexResponse b u p S)) ∧
          Integrable (fun x ↦ (x - peak b.side p)^2)
            (fSum (energy b.side p) (complexResponse b u p S)) ∧
          (∫ x, (x - peak b.side p)^2 ∂fSum (energy b.side p) (complexResponse b u p S)) < ε ∧
          ∀ δ : ℝ, 0 < δ → (fSum (energy b.side p) (complexResponse b u p S)).real
            {x | δ ≤ |x - peak b.side p|} < ε / δ^2 := by sorry

theorem longitudinal_limit {ι : Type*} {l : Filter ι} {B : ι → Box}
    {f : (i : ι) → State (B i).N} {U : (i : ι) → Set (Amp (B i).N)} {k : ι → Wave}
    (h : ∀ i, ComplexGround (B i) (f i)) (hc : ∀ i, Complete (B i) (U i))
    (hk : ∀ i, k i ≠ 0) (hℓ : ∀ᶠ i in l, 1 ≤ (B i).side)
    (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    {K : ℝ} (hK : ∀ᶠ i in l, energy (B i).side (k i) ≤ K) :
    Tendsto (fun i ↦ ∫ x, (x - peak (B i).side (k i))^2
      ∂fSum (energy (B i).side (k i)) (complexResponse (B i) (f i) (k i) (U i))) l (𝓝 0) := by sorry

/- Separated balls, labelled complex tests and canonical probability. -/
theorem uniform_shortage :
    ∃ R α C c : ℝ, 40 ≤ R ∧ 0 < α ∧ 0 < C ∧ 0 < c ∧
      ∀ (b : Box) (u : State b.N), R < b.side/2 → 1 ≤ b.density → ComplexGround b u →
      ∀ t : Finset (UnitAddTorus (Fin 3)), t.Nonempty → disjointRegions b.side R t →
        (∀ (v : State b.N) (A : UnitAddTorus (Axis b.N) → ℂ), represents v A →
          Domain b.side (realPart v) → Domain b.side (imagPart v) →
          α * b.density * (t.card:ℝ) * complexMass v ≤
            complexForm b.side v - complexForm b.side u * complexMass v +
              C * meanAt A (particleCount b.side R t)) ∧
        (∀ F, represents u F →
          (∫ X in {X | particleCount b.side R t X ≤ c * b.density * (t.card:ℝ)},
            ‖F X‖^2 ∂boxHaar b.N) ≤ Real.exp (-(2*c*b.density*(t.card:ℝ)))) := by sorry

/- Infrared tightness is an explicit hypothesis of this implication. -/
theorem tight_depletion {ι : Type*} {l : Filter ι} {A : ι → Box}
    {f : (i : ι) → State (A i).N} (h : ∀ i, ComplexGround (A i) (f i))
    (hl : ∀ᶠ i in l, 1 ≤ (A i).side) (hd : Tendsto (fun i ↦ (A i).density) l atTop)
    (hI : ∀ ε : ℝ, 0 < ε → ∃ u : ℝ, 0 < u ∧
      ∀ᶠ i in l, Low (energy (A i).side) (occupations (f i)) (u^2) ((A i).volume * ε)) :
    Tendsto (fun i ↦ (A i).density * (1 - complexQ (f i)) - boxSum (A i).side) l (𝓝 0) ∧
    Tendsto (fun i ↦ occupationDistance (A i) (f i)) l (𝓝 0) := by sorry

/- Joint oscillation of the actual point field on a spatial family of quadratic growth. -/
theorem uniform_field :
    ∃ R : ℝ, 40 ≤ R ∧ ∀ T L : ℝ, 1 ≤ T → 1 ≤ L →
      ∃ B D c : ℝ, 0 < B ∧ 1 ≤ D ∧ 0 < c ∧ ∀ b : Box,
        3*(T+R) < b.side/2 → D ≤ b.density →
        ∃ G : UnitAddTorus (Fin 3) → ℝ,
          MemLp (fun x ↦ (G x:ℂ)) 2 (Measure.pi fun _ ↦ AddCircle.haarAddCircle) ∧
          (∀ q : Wave, (∫ x : UnitAddTorus (Fin 3),
            (∏ a, fourier (-q a) (x a)) * (G x:ℂ) ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle)) =
            ((green b.side q / b.volume:ℝ):ℂ)) ∧
          ∀ (u : State b.N) F, ComplexGround b u → represents u F →
          ∀ t : Finset (UnitAddTorus (Fin 3)), t.Nonempty → disjointRegions b.side R t →
          (∀ x r, 1 ≤ r → (∑ z ∈ t, if imageRadius b.side (siteDelta x z) ≤ r
            then (1:ℝ) else 0) ≤ L*r^2) →
          ∀ A : Set (UnitAddTorus (Axis b.N)), MeasurableSet A → (∀ X ∈ A, ∀ z ∈ t, ∀ a : ℝ, B ≤
            b.volume * ∫ x in {x | imageRadius b.side (siteDelta x z) ≤ T},
              ((∑ i : Fin b.N, G (siteDelta (fun j ↦ X (i,j)) x)) / b.density - a)^2
                ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle)) →
          (∫ X in A, ‖F X‖^2 ∂boxHaar b.N) ≤ Real.exp (-(c*b.density*t.card)) := by sorry

theorem canonical_product (b : Box) (hl : 1 < b.side/2) :
    let μ := Measure.pi fun _ : Fin 3 ↦ AddCircle.haarAddCircle
    ∃ (G : UnitAddTorus (Fin 3) → ℝ) (K : ℝ → UnitAddTorus (Fin 3) → ℝ),
      MemLp (fun z ↦ (G z:ℂ)) 2 μ ∧
      (∀ q : Wave, (∫ z, (∏ a, fourier (-q a) (z a)) * (G z:ℂ) ∂μ) =
        ((green b.side q / b.volume:ℝ):ℂ)) ∧
      (∀ s, 0 < s → Continuous (K s) ∧ (∀ z, 0 < K s z) ∧ (∫ z, K s z ∂μ) = 1 ∧
        (∀ q : Wave, (∫ z, (∏ a, fourier (-q a) (z a)) * (K s z:ℂ) ∂μ) =
          (Real.exp (-s * energy b.side q):ℂ)) ∧
        (∫ z, K s z * Real.exp ((8*s)⁻¹ * imageRadius b.side z^2) ∂μ) ≤ 4) ∧
      ∀ (u : State b.N) F, ComplexGround b u → represents u F → ∀ T ε : ℝ,
        0 < T → 0 < ε → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ n : ℕ, n*s ≤ T →
        let P := fun (A : UnitAddTorus (Axis b.N) → ℂ) (X : UnitAddTorus (Axis b.N)) ↦
          (Real.exp (s*(complexForm b.side u - pointPotential b G X)):ℂ) *
            ∫ Y, A Y * ((∏ i : Fin b.N, K s (fun j ↦ X (i,j) - Y (i,j)) : ℝ):ℂ) ∂boxHaar b.N
        MemLp (P^[n] F) 2 (boxHaar b.N) ∧
        Real.sqrt (∫ X, ‖P^[n] F X - F X‖^2 ∂boxHaar b.N) ≤ ε := by sorry

def trajectoryWeight (b : Box) (G : UnitAddTorus (Fin 3) → ℝ)
    (K : ℝ → UnitAddTorus (Fin 3) → ℝ) (E s : ℝ) (F : UnitAddTorus (Axis b.N) → ℂ)
    {n : ℕ} (X : Fin (n+2) → UnitAddTorus (Axis b.N)) :=
  ((∏ i : Fin n, Real.exp (s*(E - pointPotential b G (X i.castSucc.succ)))) *
   (∏ i : Fin (n+1), ∏ k : Fin b.N, K s (siteDelta (fun a ↦ X i.succ (k,a))
      (fun a ↦ X i.castSucc (k,a))))) *
   (‖F (X 0)‖ * ‖F (X (Fin.last (n+1)))‖)

def confinedCount (b : Box) (R : ℝ) (z : UnitAddTorus (Fin 3))
    {n : ℕ} (X : Fin (n+2) → UnitAddTorus (Axis b.N)) :=
  ∑ k : Fin b.N, if imageRadius b.side (siteDelta (fun a ↦ X (Fin.last (n+1)) (k,a)) z) ≤ R ∧
    (∀ i, imageRadius b.side (siteDelta (fun a ↦ X i (k,a))
      (fun a ↦ X (Fin.last (n+1)) (k,a))) ≤
      1 / (↑(4:ℕ):ℝ)) then (1:ℝ) else 0

theorem uniform_confined (L : ℝ) (hL : 1 ≤ L) :
    ∃ R a c T d : ℝ, 40 ≤ R ∧ 0 < a ∧ 0 < c ∧ 0 < T ∧ 1 ≤ d ∧ ∀ b : Box,
      3*R < b.side/2 → d ≤ b.density →
      let μ := Measure.pi fun _ : Fin 3 ↦ AddCircle.haarAddCircle
      ∃ (G : UnitAddTorus (Fin 3) → ℝ) (K : ℝ → UnitAddTorus (Fin 3) → ℝ),
        MemLp (fun z ↦ (G z:ℂ)) 2 μ ∧
        (∀ q : Wave, (∫ z, (∏ j, fourier (-q j) (z j)) * (G z:ℂ) ∂μ) =
          ((green b.side q / b.volume:ℝ):ℂ)) ∧
        (∀ s, 0 < s → Continuous (K s) ∧ (∀ z, 0 < K s z) ∧ (∫ z, K s z ∂μ) = 1 ∧
          ∀ q : Wave, (∫ z, (∏ j, fourier (-q j) (z j)) * (K s z:ℂ) ∂μ) =
            (Real.exp (-s * energy b.side q):ℂ)) ∧
        ∀ (u : State b.N) F, ComplexGround b u → represents u F → ∀ τ : ℝ, 0 < τ → τ ≤ T →
        let ν := fun D : ℕ ↦ Measure.pi fun _ : Fin (2^D-1+2) ↦ boxHaar b.N
        let W := fun D : ℕ ↦ trajectoryWeight b G K (complexForm b.side u)
          (τ/2^D) F (n:=2^D-1)
        (∀ D, Integrable (W D) (ν D)) ∧
        Tendsto (fun D ↦ ∫ X, W D X ∂ν D) atTop (𝓝 1) ∧
        ∀ t : Finset (UnitAddTorus (Fin 3)), t.Nonempty → disjointRegions b.side R t →
        (∀ x r, 1 ≤ r → (∑ z ∈ t, if imageRadius b.side (siteDelta x z) ≤ r
          then (1:ℝ) else 0) ≤ L*r^2) →
        ∀ᶠ D : ℕ in atTop, ∀ S, MeasurableSet S →
          (∀ X ∈ S, ∀ z ∈ t, confinedCount b R z (n:=2^D-1) X ≤ a*b.density) →
          (∫ X in S, W D X ∂ν D) ≤ Real.exp (-(c*b.density*t.card)) := by sorry

theorem all_box_errors {ι : Type*} {l : Filter ι} {B : ι → Box}
    {f : (i : ι) → State (B i).N} (h : ∀ i, ComplexGround (B i) (f i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop) :
    Tendsto (fun i ↦ (B i).density * (1 - complexQ (f i)) - boxSum (B i).side) l (𝓝 0) ∧
    Tendsto (fun i ↦ occupationDistance (B i) (f i)) l (𝓝 0) := by sorry

theorem depletion_coefficient {ι : Type*} {l : Filter ι} {B : ι → Box}
    {f : (i : ι) → State (B i).N} (h : ∀ i, ComplexGround (B i) (f i))
    (hl : Tendsto (fun i ↦ (B i).side) l atTop) (hd : Tendsto (fun i ↦ (B i).density) l atTop) :
    Tendsto (fun i ↦ (B i).density * (1 - complexQ (f i))) l (𝓝 depletionConstant) := by sorry

theorem uniform_depletion {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (b : Box) (f : State b.N), 1 ≤ b.side → D ≤ b.density →
      ComplexGround b f → |b.density * (1 - complexQ f) - boxSum b.side| < ε ∧
        occupationDistance b f < ε := by sorry

theorem uniform_bec :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (b : Box) (f : State b.N), 1 ≤ b.side → D ≤ b.density →
      ComplexGround b f → 0 ≤ 1 - complexQ f ∧
        1 - complexQ f ≤ (972 * depletionConstant + 1) / b.density := by sorry

theorem high_density_bec {ι : Type*} {l : Filter ι} {B : ι → Box}
    {f : (i : ι) → State (B i).N} (h : ∀ i, ComplexGround (B i) (f i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop) :
    Tendsto (fun i ↦ complexQ (f i)) l (𝓝 1) := by sorry

theorem atomic_depletion {ι : Type*} {l : Filter ι} {B : ι → Box}
    {f : (i : ι) → State (B i).N} {ρ rs k : ι → ℝ}
    (h : ∀ i, ComplexGround (B i) (f i)) (hl : Tendsto (fun i ↦ (B i).side) l atTop)
    (hk : ∀ i, 0 < k i) (hr : ∀ i, 0 < rs i) (hs : Tendsto rs l (𝓝 0))
    (hu : ∀ i, (B i).density = k i / (16 * π))
    (hp : ∀ i, k i ^ 4 = 16 * π * ρ i) (hv : ∀ i, 4 * π * ρ i * rs i ^ 3 = 3) :
    Tendsto (fun i ↦ (1 - complexQ (f i)) / (rs i) ^ (3/4 : ℝ)) l
      (𝓝 (atomicScale * depletionConstant)) := by sorry

theorem longitudinal_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box) (u : State b.N) (S : Set (Amp b.N)) (p : Wave),
      1 ≤ b.side → 1 ≤ b.density → ComplexGround b u → Complete b S → p ≠ 0 →
        (∫ x, (x - peak b.side p)^2 ∂fSum (energy b.side p) (complexResponse b u p S)) /
            peak b.side p^2 ≤ C * energy b.side p /
              (b.density^(2/7 : ℝ) * max 1 (radius b.side p)^3) := by sorry

theorem relative_concentration {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (b : Box) (u : State b.N) (S : Set (Amp b.N)) (p : Wave),
      1 ≤ b.side → D ≤ b.density → ComplexGround b u → Complete b S → p ≠ 0 →
        IsProbabilityMeasure (fSum (energy b.side p) (complexResponse b u p S)) ∧
        Integrable (fun x ↦ (x - peak b.side p)^2)
          (fSum (energy b.side p) (complexResponse b u p S)) ∧
        (∫ x, (x - peak b.side p)^2 ∂fSum (energy b.side p) (complexResponse b u p S)) /
            peak b.side p^2 < ε ∧
        ∀ δ : ℝ, 0 < δ → (fSum (energy b.side p) (complexResponse b u p S)).real
          {x | δ * peak b.side p ≤ |x - peak b.side p|} < ε / δ^2 := by sorry

end CoulombBEC
