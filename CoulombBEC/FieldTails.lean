module

public import CoulombBEC.TaggedCost

/-!
# Uniform integrability of sampled fields on every fixed band
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {t : Finset Wave} {c : Wave → ℝ} {P R : ℝ}

/-- A bounded fraction of the squared field, close to one on unusually large values. -/
def exceptional (M : ℝ) (z : ℂ) := ‖z‖^2 / (M^2 + ‖z‖^2) * ‖z‖^2

theorem exceptional_cont {α : Type*} [TopologicalSpace α] {f : α → ℂ}
    {M : ℝ} (hM : 0 < M) (hf : Continuous f) :
    Continuous (fun X ↦ exceptional M (f X)) :=
  ((hf.norm.pow 2).div (continuous_const.add (hf.norm.pow 2))
    (fun X ↦ (show M^2 + ‖f X‖^2 ≠ 0 by positivity))).mul (hf.norm.pow 2)

def exceptionalLoad (b : Box) (t : Finset Wave) (c : Wave → ℝ) (F : FieldFn b.N) :=
  ∑ i, expect F (fun X ↦ exceptional b.N (fieldValue t c i X))

def tailRate (P R d A : ℝ) :=
  taggedCost P / d + 9 * fieldDirichlet P / (2*R) + 8*R * diffLoad P d A

theorem FieldTest.exceptional_le (k : FieldTest b F t c) (hF : RealWave F ψ) :
    exceptionalLoad b t c F ≤ k.cost := by
  refine sum_le_sum fun i _ ↦ ?_
  have hc := fieldValue_cont t c i
  refine expect_mono hF.lp (exceptional_cont b.num_pos hc) ((k.cut i).cont.mul (hc.norm.pow 2))
    (fun X ↦ ?_)
  have := b.num_pos
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity :
    0 < (b.N:ℝ)^2 + ‖fieldValue t c i X‖^2)).mpr ((k.cut i).lower X |>.trans_eq (mul_comm ..)))
    (sq_nonneg _)

theorem Ground.field_tails (h : Ground b ψ) (hF : RealWave F ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ q ∈ t, c q^2 ≤ green b.side q) (hR : 0 < R) :
    exceptionalLoad b t c F ≤ (b.N:ℝ)^2 * b.volume *
      tailRate P R b.density (chargeError b ψ) := by
  obtain ⟨k⟩ := hF.field_test h.1 t c
  have hh := k.current_total h hF hl hd ht hP hz hc
  have hk := k.compare h hF hl hd ht hP hz hc R
  have hn := b.num_pos
  have hv := b.vol_pos
  refine (k.exceptional_le hF).trans ?_
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2*R by positivity)).mp
  rw [tailRate]
  have he : (b.N:ℝ)^2 * b.volume * (taggedCost P / b.density) =
      b.N * b.volume^2 * taggedCost P := by
    unfold Box.density
    field_simp
  linear_combination (norm := (field_simp;ring_nf;exact le_rfl)) hk + 2*R*hh - 2*R*he

end CoulombBEC
