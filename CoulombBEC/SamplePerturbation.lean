module

public import CoulombBEC.UniformMotion

/-!
# Stability of displacement and fitted displacement under endpoint error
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

def constant (b : Box) (F : FieldFn b.N) : Vec b := fun _ ↦ F
theorem len_constant (b : Box) (F : FieldFn b.N) :
    len b (constant b F) = √b.density * waveSize F := by
  let _ : Nonempty (Fin b.N) := Fin.pos_iff_nonempty.mp b.particles
  simp [len,constant,rms,sqrt_sq (waveSize_nn _)]

theorem len_step_le (hF : MemLp F 2 volume) (r : Site) :
    len b (step b F r) ≤ 2 * (√b.density * waveSize F) := by
  have hh : Valid b (constant b F) := fun _ ↦ hF
  have he : step b F r = push b r (constant b F) - constant b F := rfl
  rw [he]
  exact (len_sub (hh.pushing r) hh).trans_eq (by rw [len_push,len_constant,two_mul])

variable {G : FieldFn b.N} {p : Vec b} {δ C : ℝ}

theorem len_residue_le (hu : Control b p δ C) (hd : 0 ≤ δ)
    (hF : MemLp F 2 volume) (r : Site) :
    len b (residue b F r p) ≤ (2+δ) * (√b.density * waveSize F) := by
  have hh : Valid b (constant b F) := fun _ ↦ hF
  have ht : times b p F = p * constant b F := rfl
  rw [residue]
  apply (len_sub (step_lp hF r) (valid_times hF hu)).trans
  rw [ht,add_mul]
  exact add_le_add (len_step_le hF r)
    ((len_mul hu.ess hd hh).trans_eq (by rw [len_constant]))

theorem len_residue_near (hu : Control b p δ C) (hd : 0 ≤ δ)
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) (r : Site) :
    len b (residue b G r p) ≤ len b (residue b F r p) +
      (2+δ)*(√b.density * waveSize (G-F)) := by
  have he : residue b G r p = residue b F r p + residue b (G-F) r p := by
    funext i X
    simp only [residue,step,times,increment,translateAt,Pi.sub_apply,Pi.add_apply]
    ring
  rw [he]
  exact (len_add (hu.residue hF r) (hu.residue (hG.sub hF) r)).trans
    (add_le_add le_rfl (len_residue_le hu hd (hG.sub hF) r))

end Walk

end CoulombBEC
