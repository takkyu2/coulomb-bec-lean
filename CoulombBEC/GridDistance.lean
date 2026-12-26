module

public import CoulombBEC.MeshTransport
public import CoulombBEC.SamplePerturbation

/-!
# The single-coordinate mean displacement on the grid is the continuum displacement of its lift
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

variable {m : ℕ+}

theorem distance_lift (b : Box) (g : Sites b.N m → ℝ) (r : Cell m.val) :
    Turn.distance g r = len b (step b (meshLift g) (meshSite r)) ^ 2 / b.density := by
  have he (i : Fin b.N) : normSq (step b (meshLift g) (meshSite r) i) =
      𝔼 Y, (Turn.diff g Y i r)^2 := by
    simp only [normSq,step,mesh_step,norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact (configuration_mesh m.val b.N).mean (fun Y ↦ (Turn.diff g Y i r)^2)
  rw [len_sq,Turn.distance,expect_eq_sum_div_card,card_univ,Fintype.card_fin,Box.density]
  simp only [he]
  have := b.vol_pos
  field_simp

theorem len_step_near {G : FieldFn b.N}
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) (r : Site) :
    len b (step b G r) ≤ len b (step b F r) + 2*(√b.density * waveSize (G-F)) := by
  have he : step b G r = step b F r + step b (G-F) r := by
    funext i X
    simp only [step,increment,translateAt,Pi.sub_apply,Pi.add_apply]
    abel
  rw [he]
  exact (len_add (step_lp hF r) (step_lp (hG.sub hF) r)).trans
    (add_le_add le_rfl (len_step_le (hG.sub hF) r))

end Walk

end CoulombBEC
