module

public import CoulombBEC.DisplacementWeights

/-!
# Applying the isolation mask and distributing the balanced endpoints
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {N : ℕ} {x : ScalePoint N} {ℓ R δ ε σ : ℝ} {p : Wave} {i j : Fin N} {X : Torus N}

theorem PairWeights.masked {n : ℕ} {F : FieldFn N} {C : ℝ} (h : PairWeights x i j n F C)
    (ha : Isolated x.side σ i j x.pos) (hr : x.r = sep x.side i j x.pos) :
    let G := F * complexifyField (gate x.side σ i j)
    let B := 2^n * (C * maskBudget n)
    x.size n G ≤ B ∧ ∀ a : Axis N, x.mark a n G ≤ B * influence x.side x.pos (i,j) a.1 := by
  have hg := gate_smooth x.hl ha.hs i j
  have hw := x.gate_weights ha hr n
  have he : x.size n (F * complexifyField (gate x.side σ i j)) ≤ 2^n * (C * maskBudget n) := by
    refine (x.size_mul h.smooth hg.cplx n).trans ?_
    rw [(x.weights_complex hg n).1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h.size hw.1 (x.size_nn _ _) h.nn) (by positivity)
  refine ⟨he,fun a ↦ ?_⟩
  have hm := (x.mark_le a n _).trans he
  by_cases hi : a.1 = i
  · simpa [influence,reach,hi] using hm
  by_cases hj : a.1 = j
  · simpa only [influence,hj,ha.partner,one_pow,mul_one] using hm
  have ht := x.mark_mul h.smooth hg.cplx a n
  rw [h.mark a hi hj,zero_mul,zero_add,(x.weights_complex hg n).2] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left (mul_le_mul h.size (hw.2 a hi hj)
    (x.mark_nn _ _ _) h.nn) (by positivity)).trans_eq ?_)
  simp only [influence,reach,ite_eq_right hi,hr]
  ring

theorem pairSign_axes (i j : Fin N) : ∑ a : Axis N, |pairSign i j a.1| ≤ 6 := by
  rw [sum_label3 (fun k ↦ |pairSign i j k|)]
  linarith [pairSign_sum i j]

theorem Isolated.pairSign_le (h : Isolated ℓ σ i j X) (k : Fin N) :
    |pairSign i j k| ≤ influence ℓ X (i,j) k := by
  by_cases hi : k = i
  · simp [pairSign,hi,h.ne,influence,reach]
  by_cases hj : k = j
  · simp [pairSign,hj,h.ne.symm,influence,h.partner]
  simp only [pairSign,ite_eq_right hi,ite_eq_right hj,sub_zero,abs_zero]
  exact influence_nn h.hl _ _ _

def opposite (i j : Fin N) (G : Three → FieldFn N) : VectorWave N :=
  fun a ↦ (pairSign i j a.1 : ℂ) • G a.2

theorem opposite_weights {G : Three → FieldFn N} {C : ℝ}
    (ha : Isolated x.side σ i j x.pos) (hg : ∀ a, BoxSmooth x.side (G a))
    (hv : ∀ a, x.size 4 (G a) ≤ C*x.r^2)
    (hm : ∀ a (b : Axis N), x.mark b 4 (G a) ≤ C*x.r^2*influence x.side x.pos (i,j) b.1) :
    VectorWeights x (opposite i j G) (fun a ↦ 6*C*influence x.side x.pos (i,j) a.1) := by
  have hc := (x.size_nn _ _).trans (hv 0)
  refine ⟨fun a ↦ (hg a.2).scale _,fun a ↦ ?_,fun b ↦ ?_⟩
  · rw [opposite,(x.weights_scale (hg _) _ _).1,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul (ha.pairSign_le _) (hv _) (x.size_nn _ _) (influence_nn x.hl _ _ _)).trans ?_
    have hu := mul_nonneg (influence_nn x.hl x.pos (i,j) a.1) hc
    linarith only [hu]
  have hn (a : Axis N) (_ : a ∈ univ) := mul_le_mul_of_nonneg_left (hm a.2 b)
    (abs_nonneg (pairSign i j a.1))
  simp only [opposite,fun a : Axis N ↦ (x.weights_scale (hg a.2) (pairSign i j a.1:ℂ) 4).2 b,
    Complex.norm_real,Real.norm_eq_abs]
  refine (sum_le_sum hn).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (pairSign_axes i j)
    (mul_nonneg hc (influence_nn x.hl _ _ _))).trans_eq (by ring)

end CoulombBEC
