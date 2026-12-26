module

public import CoulombBEC.ProductForms
public import CoulombBEC.PlaneOperators

/-!
# Position representatives of all phase-modulated coordinate operators
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f : Amp N}

namespace WaveFrame
variable (A : WaveFrame ℓ f)

def jetView (k : Config N) (a : Axis N) : FieldFn N :=
  fun X ↦ character k X * (2 * A.D a X + (component ℓ k a:ℂ) * A.val X)

def stressView (k : Config N) (a c : Axis N) : FieldFn N :=
  fun X ↦ character k X * (A.H c a X + (component ℓ k a:ℂ) * A.D c X)

theorem jet_view (k : Config N) (a : Axis N) : RealWave (A.jetView k a) (jetPart ℓ k a f) := by
  unfold jetView
  simpa only [jetPart,neg_neg,Complex.ofReal_ofNat] using
    ((((A.first a).scale 2).add (A.base.scale (component ℓ k a))).move (-k))

theorem stress_view (k : Config N) (a c : Axis N) :
    RealWave (A.stressView k a c) (stressPart ℓ k a c f) := by
  unfold stressView
  simpa only [stressPart,neg_neg] using
    (((A.second c a).add ((A.first c).scale (component ℓ k a))).move (-k))

def jetTotal (p : Wave) : FieldFn N := fun X ↦ ∑ i, ∑ a,
  (component ℓ (kick i p) a : ℂ) * A.jetView (kick i p) a X

def stressTotal (p : Wave) : FieldFn N := fun X ↦ ∑ i, ∑ a, ∑ c,
  ((component ℓ (kick i p) a * component ℓ (kick i p) c : ℝ):ℂ) * A.stressView (kick i p) a c X

theorem jet_total (p : Wave) : RealWave (A.jetTotal p) (current ℓ p f) := by
  simp only [current,jet_parts]
  exact RealWave.sum univ fun i _ ↦ RealWave.sum univ fun a _ ↦
    (A.jet_view (kick i p) a).scale _

theorem stress_total (p : Wave) : RealWave (A.stressTotal p) (stressOperator ℓ p f) := by
  simp only [stressOperator,stress_parts]
  exact RealWave.sum univ fun i _ ↦ RealWave.sum univ fun a _ ↦ RealWave.sum univ fun c _ ↦
    (A.stress_view (kick i p) a c).scale _

end WaveFrame

end CoulombBEC
