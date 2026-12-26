module

public import CoulombBEC.PhysicalChange
public import CoulombBEC.PlaneFlux
public import CoulombBEC.RelativeDual

/-!
# Flux formula for the regularized commutator and the density force
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {f g : Amp b.N}
  {W : FieldFn b.N} {T Q : Axis b.N → FieldFn b.N}

def rawField (ℓ : ℝ) {N : ℕ} (p : Wave) (T Q : Axis N → FieldFn N) (a : Axis N) :=
  (-4 : ℂ) • planeVector ℓ p T a + Q a

namespace WaveFrame

variable (A : WaveFrame b.side f) (B : WaveFrame b.side g)

theorem smooth_change (ha : Eigen b (form b.side f) f) (hb : Eigen b (form b.side g) g)
    (p : Wave) (hd : ∀ a, AxisJet b.side a W (T a))
    (hr : ∀ x, conj (W x) = W x)
    (hq : ∀ a, AxisJet b.side a (planeScalar b.side p T) (Q a)) :
    A.changeValue B p (W*B.val) (W*A.val) (gap b f g) =
      ∑ a, A.flux B a (rawField b.side p T Q a) := by
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.mp b.particles
  have hw := (hd (j,0)).val
  rw [changeValue,A.plane_first B hw hd hr,A.plane_second B hw hd hr,gap,
    A.first_commutator B ha hb hq]
  rw [mul_neg,← neg_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [rawField,A.flux_add B a ((planeVector_bdd b.side p (fun a ↦ (hd a).coeff) a).smul _)
    (hq a).coeff,A.flux_smul]

theorem smooth_flux (ha : Ground b f) (hb : Eigen b (form b.side g) g)
    (p : Wave) (hd : ∀ a, AxisJet b.side a W (T a))
    (hr : ∀ x, conj (W x) = W x)
    (hq : ∀ a, AxisJet b.side a (planeScalar b.side p T) (Q a)) :
    A.changeValue B p (W*B.val) (W*A.val) (gap b f g) =
      A.fluxFunctional B (fun a ↦ rawField b.side p T Q a * A.val) := by
  rw [A.smooth_change B ha.eigen hb p hd hr hq]
  exact sum_congr rfl fun a _ ↦ A.flux_pair B ha _
    (((planeVector_bdd b.side p (fun a ↦ (hd a).coeff) a).smul _).add (hq a).coeff)

end WaveFrame

end CoulombBEC
