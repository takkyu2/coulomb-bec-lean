module

public import CoulombBEC.ParticleModel

/-!
# Concatenating finite displacements without amplification of the first residual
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

variable {δ C e α D K L : ℝ} {r s : Site}

theorem Fitted.enlarge (h : Fitted b F r δ C e) (ha : δ ≤ α) (hd : C ≤ D) (hk : e ≤ K) :
    Fitted b F r α D K := by
  obtain ⟨u,hu,he⟩ := h
  exact ⟨u,⟨hu.cont,hu.flat,fun i X ↦ (hu.size i X).trans ha,fun i j hij X z ↦
    (hu.second i j hij X z).trans (div_le_div_of_nonneg_right hd b.density_pos.le)⟩,he.trans hk⟩

theorem fitted_zero (b : Box) (F : FieldFn b.N) : Fitted b F 0 0 0 0 := by
  have ht (i : Fin b.N) : place i 0 = 0 := by ext; simp [place]
  refine ⟨0,⟨fun _ ↦ continuous_const,fun _ _ _ ↦ rfl,fun _ _ ↦ by simp,
    fun _ _ _ _ _ ↦ by simp⟩,?_⟩
  have hz : residue b F 0 0 = 0 := by
    funext i X
    simp [residue,step,times,increment,translateAt,ht]
  rw [hz,len_zero]

theorem join_id (r s : Site) (u v : Vec b) :
    residue b F (r+s) (u+push b r v) =
      residue b F r u + push b r (residue b F s v) + (push b r v * step b F r) := by
  funext i X
  simp only [residue,times,push,step,increment,translateAt,Pi.add_apply,Pi.sub_apply,
    Pi.mul_apply,place_add,add_assoc]
  ring

theorem Fitted.join (h : Fitted b F r δ C e) (k : Fitted b F s α D K)
    (hf : MemLp F 2 volume) (ha : 0 ≤ α) (hl : len b (step b F r) ≤ L) :
    Fitted b F (r+s) (δ+α) (C+D) (e + K + α * L) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hk⟩ := k
  have hx := hu.residue hf r
  have hy := (hv.residue hf s).pushing r
  have hp := (hv.pushed r).ess
  have hz : Valid b (push b r v * step b F r) := fun i ↦ (hp i).lp (step_lp hf r i)
  refine ⟨_,hu.plus (hv.pushed r),?_⟩
  rw [join_id]
  apply (len_add (hx.plus hy) hz).trans
  apply add_le_add ((len_add hx hy).trans (add_le_add he ((len_push ..).le.trans hk)))
  exact (len_mul hp ha (step_lp hf r)).trans (mul_le_mul_of_nonneg_left hl ha)

end Walk

end CoulombBEC
