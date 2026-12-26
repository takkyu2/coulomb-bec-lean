module

public import CoulombBEC.ModelComposition

/-!
# Reversing a fitted displacement and controlling the error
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

variable {δ C e K : ℝ} {r s : Site}

theorem len_neg (b : Box) (p : Vec b) : len b (-p) = len b p := by
  simp only [len,waveSize,normSq,Pi.neg_apply,norm_neg]

theorem place_negative {N : ℕ} (i : Fin N) (s : Site) : place i (-s) = -place i s := by
  ext a
  simp [place]
  split <;> simp

theorem step_neg (F : FieldFn b.N) (r : Site) :
    step b F (-r) = -push b (-r) (step b F r) := by
  funext i X
  simp [step,push,increment,translateAt,place_negative]

theorem reverse_id (F : FieldFn b.N) (r : Site) (u : Vec b) :
    residue b F (-r) (-push b (-r) u) =
      -(push b (-r) (residue b F r u) + push b (-r) u * step b F (-r)) := by
  funext i X
  simp only [residue,step,push,increment,translateAt,times,Pi.add_apply,Pi.neg_apply,Pi.mul_apply,
    Pi.sub_apply,place_negative,add_assoc,neg_add_cancel,add_zero]
  ring

theorem Control.negative {u : Vec b} (h : Control b u δ C) : Control b (-u) δ C where
  cont i := (h.cont i).neg
  flat i X z := by simp only [Pi.neg_apply,h.flat]
  size i X := by simpa using h.size i X
  second i j hij X z := by
    simp only [Pi.neg_apply,neg_sub_neg,norm_sub_rev (u i X)]
    exact h.second i j hij X z

theorem Fitted.reverse (h : Fitted b F r δ C e) (hf : MemLp F 2 volume)
    (ha : 0 ≤ δ) (hl : len b (step b F r) ≤ K) : Fitted b F (-r) δ C (e + δ*K) := by
  obtain ⟨u,hu,he⟩ := h
  have hp := (hu.pushed (-r)).ess
  have hy := step_lp hf (-r)
  have hq : Valid b (push b (-r) u * step b F (-r)) := fun i ↦ (hp i).lp (hy i)
  refine ⟨_,(hu.pushed (-r)).negative,?_⟩
  rw [reverse_id,len_neg]
  apply (len_add ((hu.residue hf r).pushing (-r)) hq).trans
  refine add_le_add ((len_push ..).le.trans he) ((len_mul hp ha hy).trans ?_)
  rw [step_neg,len_neg,len_push]
  exact mul_le_mul_of_nonneg_left hl ha

end Walk

end CoulombBEC
