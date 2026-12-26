module

public import CoulombBEC.JetIteration

/-!
# Localized form bounds for real-valued tests with a logarithmic derivative bound
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ C D : ℝ} {F : FieldFn N}
    {V : Fin N → FieldFn N} {dV : Fin N → Axis N → FieldFn N} {P : Fin N → Torus N → ℝ}

def picked (C D : ℝ) (P : Fin N → Torus N → ℝ) (V : Fin N → FieldFn N)
    (i : Fin N) (X : Torus N) := (P i X - C * D) * ‖V i X‖^2

theorem pick_cont (hp : ∀ i, Continuous (P i)) (hv : ∀ i, Observable ℓ (V i) (dV i))
    (C D : ℝ) (i : Fin N) : Continuous (picked C D P V i) :=
  ((hp i).sub continuous_const).mul ((hv i).cont.1.norm.pow _)

theorem pick_finset (hf : MemLp F 2 volume) (hp : ∀ i, Continuous (P i))
    (hc : 0 ≤ C) (hv : ∀ i, Observable ℓ (V i) (dV i))
    (hr : ∀ i X, conj (V i X) = V i X)
    (hs : ∀ i X, ‖V i X‖ ≤ 1/2)
    (hD : ∀ i X, 4 * jetEnergy (dV i) X ≤ D * ‖V i X‖^2)
    (h : ∀ I : Finset (Fin N), JetBound ℓ C F (fun X ↦ ∑ i ∈ I, P i X))
    (I J : Finset (Fin N)) (hd : Disjoint I J) :
    JetBound ℓ C F (fun X ↦ (∑ i ∈ J, P i X) + ∑ i ∈ I, picked C D P V i X) := by
  induction I using Finset.induction_on generalizing J with
  | empty =>
    intro U dU hu
    simpa using h J hu
  | @insert k I hk ih =>
    obtain ⟨hk',hd'⟩ := disjoint_insert_left.mp hd
    let H := fun X ↦ (∑ i ∈ J, P i X) + ∑ i ∈ I, picked C D P V i X
    have hh : Continuous H := (continuous_finsetSum J (fun i _ ↦ hp i)).add
      (continuous_finsetSum I (fun i _ ↦ pick_cont hp hv C D i))
    have hK : JetBound ℓ C F (fun X ↦ H X + P k X) := by
      intro U dU hu
      simpa only [H,sum_insert hk',add_assoc,add_comm,add_left_comm] using
        ih (insert k J) (disjoint_insert_right.mpr ⟨hk,hd'⟩) hu
    intro U dU hu
    have ht := JetBound.select_real hf hh (hp k) hc (ih J hd') hK (hv k) (hr k) (hs k) hu
    have h1 := continuous_finsetSum (insert k I) (fun i _ ↦ pick_cont hp hv C D i)
    have h2 : Continuous (fun X ↦ H X +
        (P k X * ‖V k X‖^2 - 4*C*jetEnergy (dV k) X)) :=
      hh.add (((hp k).mul ((hv k).cont.1.norm.pow _)).sub
        (continuous_const.mul (hv k).energy_cont))
    refine le_trans (expect_mono hf ?_ ?_ ?_) ht
    · exact ((continuous_finsetSum J (fun i _ ↦ hp i)).add h1).mul (hu.cont.1.norm.pow _)
    · exact h2.mul (hu.cont.1.norm.pow _)
    · intro X
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simp only [sum_insert hk,H,picked]
      linear_combination C * hD k X

end CoulombBEC
