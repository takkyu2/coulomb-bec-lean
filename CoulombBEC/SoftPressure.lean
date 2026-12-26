module

public import CoulombBEC.SelectCharge

/-!
# Soft selection of charges with no dependence on the number of branches
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ C : ℝ} {F : FieldFn N} {ι : Type} {s : Finset ι}
    {v : Fin N → ι → Config N} {c : ι → ℝ}
    {P : Fin N → Torus N → ℝ}

def selectAt (ℓ C : ℝ) (P : Fin N → Torus N → ℝ) (s : Finset ι)
    (v : Fin N → ι → Config N) (c : ι → ℝ) (i : Fin N) (X : Torus N) :=
  P i X * ‖trigSum s (v i) c X‖^2 - C * selectionEnergy ℓ s (v i) c X

theorem select_cont (hp : ∀ i, Continuous (P i)) (ℓ C : ℝ) (s : Finset ι)
    (v : Fin N → ι → Config N) (c : ι → ℝ) (i : Fin N) :
    Continuous (selectAt ℓ C P s v c i) :=
  ((hp i).mul ((trig_observable ℓ s (v i) c).cont.1.norm.pow _)).sub
    (continuous_const.mul (selection_cont ℓ s (v i) c))

theorem select_finset (hf : MemLp F 2 volume) (hp : ∀ i, Continuous (P i))
    (hv : ∀ i, PacketCentered ℓ s (v i) c)
    (h : ∀ I : Finset (Fin N), JetBound ℓ C F (fun X ↦ ∑ i ∈ I, P i X))
    (I J : Finset (Fin N)) (hd : Disjoint I J) :
    JetBound ℓ C F (fun X ↦ (∑ i ∈ J, P i X) +
      ∑ i ∈ I, selectAt ℓ C P s v c i X) := by
  induction I using Finset.induction_on generalizing J with
  | empty =>
    intro U dU hu
    simpa using h J hu
  | @insert k I hk ih =>
    obtain ⟨hk',hd'⟩ := disjoint_insert_left.mp hd
    have hK : JetBound ℓ C F (fun X ↦
        ((∑ i ∈ J, P i X) + ∑ i ∈ I, selectAt ℓ C P s v c i X) + P k X) := by
      intro U dU hu
      simpa only [sum_insert hk',add_assoc,add_comm,add_left_comm] using
        ih (insert k J) (disjoint_insert_right.mpr ⟨hk,hd'⟩) hu
    intro U dU hu
    have ht := (hv k).select (H := fun X ↦ (∑ i ∈ J, P i X) +
      ∑ i ∈ I, selectAt ℓ C P s v c i X) hf
      ((continuous_finsetSum J (fun i _ ↦ hp i)).add (continuous_finsetSum I
        (fun i _ ↦ select_cont hp ℓ C s v c i))) (hp k) (ih J hd') hK hu
    simpa only [sum_insert hk,selectAt,add_assoc,add_comm,add_left_comm] using ht

variable {b : Box} {g : Amp b.N} {G : FieldFn b.N}

theorem Ground.soft_pressure (h : Ground b g) (hl : 1 ≤ b.side) (hG : RealWave G g)
    {u : Fin b.N → ι → Config b.N} (hv : ∀ i, PacketCentered b.side s (u i) c) :
    JetBound b.side (8*b.N) G
      (fun X ↦ ∑ i, selectAt b.side (8*b.N) (CoulombBEC.pressure b.side) s u c i X) := by
  intro U dU hu
  simpa only [sum_empty,zero_add] using select_finset hG.lp (continuous_pressure b.side_pos)
    hv (h.pressure hl hG) univ ∅ (disjoint_empty_right _) hu

end CoulombBEC
