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

end CoulombBEC
