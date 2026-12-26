module

public import CoulombBEC.TruncationLength
public import CoulombBEC.SignedStep

/-!
# Closing the local fit from a small untruncated cost and a quadratic clipping bound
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

variable {δ C : ℝ} {r : Site}

theorem scaled_lp {p : Vec b} (hp : Valid b p) (x : ℝ) :
    Valid b ((x:ℂ) • p) := fun i ↦ (hp i).const_mul (x:ℂ)

theorem fit_step {v w : Vec b} (hF : MemLp F 2 volume) (hv : Valid b (times b v F))
    (hw : Control b w δ C) (he : len b (times b v F - times b w F) ≤ δ/2)
    {x : ℝ} (hx : 0 < x) (ha : len b (residue b F r ((x:ℂ) • v)) ≤ x*(δ/2)) :
    Fitted b F r (x*δ) (x*C) (x*δ) := by
  refine ⟨_,control_scale hw hx.le,?_⟩
  have hid : residue b F r ((x:ℂ) • w) = residue b F r ((x:ℂ) • v) +
      (x:ℂ) • (times b v F - times b w F) := by
    funext i X
    simp only [residue,times,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hr : Valid b (residue b F r ((x:ℂ) • v)) := by
    apply (step_lp hF r).minus
    have heq : times b ((x:ℂ) • v) F = (x:ℂ) • times b v F := by
      funext i X
      simp only [times,Pi.smul_apply,smul_eq_mul,mul_assoc]
    rw [heq]
    exact scaled_lp hv x
  rw [hid]
  apply (len_add hr (scaled_lp (hv.minus (valid_times hF hw)) x)).trans
  rw [len_scale hx.le]
  linarith only [ha,mul_le_mul_of_nonneg_left he hx.le]

theorem short_raw (hF : RealWave F ψ) (hf : Domain b.side ψ) (hδ : 0 < δ)
    {t : Finset Wave} {c : Wave → ℝ} (a : Fin 3)
    (he : (∑ i, mass (momentum b.side (i,a) ψ -
      (b.N:ℝ)⁻¹ • taggedField t c ψ i)) < b.volume * (δ/2)^2) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), len b (residue b F (axisShift b.side x a)
      ((x:ℂ) • raw b t c)) ≤ x*(δ/2) := by
  filter_upwards [(raw_sum hF hf t c a).eventually_le_const he,self_mem_nhdsWithin]
    with x hx ht
  have hp : 0 < x := ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [len_sq,div_le_iff₀ b.vol_pos,mul_pow]
  exact ((div_le_iff₀ (sq_pos_of_pos hp)).mp hx).trans_eq (by ring)

end Walk

end CoulombBEC
