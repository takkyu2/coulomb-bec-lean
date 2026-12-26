module

public import CoulombBEC.ShiftedTails

/-!
# One-particle finite differences under a sampled-field weight
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

variable {N : ℕ} {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {t : Finset Wave}
    {c : Wave → ℝ} {P R M δ : ℝ}

def translateAt (i : Fin N) (r : Site) (G : FieldFn N) : FieldFn N :=
  fun X ↦ G (X+place i r)

def increment (i : Fin N) (r : Site) (G : FieldFn N) : FieldFn N :=
  fun X ↦ translateAt i r G X - G X

theorem increment_lp {G : FieldFn N} (h : MemLp G 2 volume) (i : Fin N) (r : Site) :
    MemLp (increment i r G) 2 volume := (translate_norm h _).sub h

def translationCost (G : FieldFn N) (r : Site) := ∑ i, normSq (increment i r G)

def movingField (t : Finset Wave) (c : Wave → ℝ) (G : FieldFn N) (r : Site) :=
  ∑ i, normSq (fun X ↦ translateAt i r (fieldValue t c i) X * increment i r G X)

theorem exc_weight (hM : 0 < M) (hδ : 0 < δ) (x f g : ℂ) :
    ‖x*(f-g)‖^2 ≤ δ*M^2 * ‖f-g‖^2 +
      2*(1+1/δ) * (exceptional M x * ‖f‖^2 + exceptional M x * ‖g‖^2) := by
  have hh : ‖f-g‖^2 ≤ 2*(‖f‖^2+‖g‖^2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le f g) 2,
      sq_nonneg (‖f‖-‖g‖)]
  rw [norm_mul,mul_pow]
  have := exceptional_nonneg M x
  linear_combination ‖f-g‖^2 * exceptional_split hM hδ x +
    (1+1/δ)*exceptional M x*hh

theorem moving_piece {G U : FieldFn N} (hG : MemLp G 2 volume) (hu : Continuous U)
    (hM : 0 < M) (hδ : 0 < δ) (i : Fin N) (r : Site) :
    normSq (fun X ↦ translateAt i r U X * increment i r G X) ≤
      δ*M^2 * normSq (increment i r G) +
        2*(1+1/δ) * (expect G (fun X ↦ exceptional M (U X)) +
          expect G (fun X ↦ exceptional M (U (X+place i r)))) := by
  have hd := normSq_int (increment_lp hG i r)
  have ha : Continuous (translateAt i r U) := hu.comp (continuous_id'.add continuous_const)
  have hb := expect_int hG (exceptional_cont hM ha)
  have ht := expect_int (translate_norm hG (place i r)) (exceptional_cont hM ha)
  have he : expect G (fun X ↦ exceptional M (U X)) =
      ∫ X, exceptional M (translateAt i r U X) * ‖G (X+place i r)‖^2 :=
    (integral_add_right_eq_self (fun X ↦ exceptional M (U X) * ‖G X‖^2) (place i r)).symm
  rw [he]
  have hv : MemLp (fun X ↦ translateAt i r U X * increment i r G X) 2 volume := by
    obtain ⟨C,hc⟩ := isCompact_univ.bddAbove_image ha.norm.continuousOn
    apply (increment_lp hG i r).of_le_mul (ha.aestronglyMeasurable.mul
      (increment_lp hG i r).aestronglyMeasurable) (c := C)
    filter_upwards with X
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hc (Set.mem_image_of_mem _ (Set.mem_univ X))) (norm_nonneg _)
  have hm := integral_mono (normSq_int hv)
    ((hd.const_mul (δ*M^2)).add ((ht.add hb).const_mul (2*(1+1/δ)))) (fun X ↦
      exc_weight hM hδ (translateAt i r U X) (G (X+place i r)) (G X))
  simp only [Pi.add_apply] at hm
  erw [integral_add (hd.const_mul _) ((ht.add hb).const_mul _),integral_const_mul,
    integral_const_mul,integral_add ht hb] at hm
  exact hm

def movingRate (P R d A δ : ℝ) :=
  2 * (1+1/δ) * (tailRate P R d A + shiftedRate P R d A)

theorem Ground.moving_field (h : Ground b ψ) (hF : RealWave F ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ q ∈ t, c q^2 ≤ green b.side q) (hR : 0 < R) (hδ : 0 < δ) (r : Site) :
    movingField t c F r ≤ δ*(b.N:ℝ)^2 * translationCost F r +
      (b.N:ℝ)^2 * b.volume * movingRate P R b.density (chargeError b ψ) δ := by
  have hh := sum_le_sum (s := univ) (fun i _ ↦ moving_piece hF.lp (fieldValue_cont t c i)
    b.num_pos hδ i r)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (add_le_add (h.field_tails hF hl hd ht hP hz hc hR)
    (h.shifted_tails hF hl hd ht hP hz hc hR r)) (by positivity : 0 ≤ 2*(1+1/δ))).trans_eq ?_
  unfold movingRate
  ring

end CoulombBEC
