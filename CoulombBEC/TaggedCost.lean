module

public import CoulombBEC.CurrentCost

/-!
# A volume-uniform bound for the whole integrated current term
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {t : Finset Wave} {c : Wave → ℝ} {P : ℝ}

def loadCost (P : ℝ) := modeBudget P * electricCost P
def derivativeCost (P : ℝ) :=
  6 * weightedRowCost P + 3 * modeBudget P * (1+P^2) * electricCost P
def taggedCost (P : ℝ) := loadCost P + 3 * derivativeCost P

variable (k : FieldTest b F t c)

theorem FieldTest.load_total (h : Ground b ψ) (hF : RealWave F ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ q ∈ t, c q^2 ≤ green b.side q) :
    (∑ i, oscillatorLoad b.side t c * pairing F (k.value i) (fun _ ↦ 1)) ≤
    b.N * b.volume^2 * loadCost P := by
  refine (sum_le_sum (s := univ) fun i _ ↦ k.load_cost hF ht hP hz hc i).trans ?_
  rw [← mul_sum,field_mean_sq hF]
  have := modeBudget_pos hP
  have := b.vol_pos
  have hn := b.num_pos
  refine (mul_le_mul_of_nonneg_left (h.electric hl hd ht hP hc)
    (by positivity : 0 ≤ b.volume * modeBudget P / b.N)).trans_eq ?_
  unfold loadCost
  field_simp

theorem FieldTest.derivative_total (h : Ground b ψ) (hF : RealWave F ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ q ∈ t, c q^2 ≤ green b.side q) (a : Fin 3) :
    ∑ i, k.derivative i a ≤ b.N * b.volume^2 * derivativeCost P := by
  have h₁ := k.rows h hF hl hd ht hP hz hc
    (d := waveD b.side a c) (fun q hq ↦ field_coord_le (hc q hq) a)
  have h₂ := k.rows h hF hl hd ht hP hz hc
    (d := waveD b.side a (switched b.side c))
    (fun q hq ↦ field_coord_le (switched_sq (hc q hq)) a)
  have h₃ := add_le_add (h.electric hl hd ht hP hc) (h.field_coord_power hl hd ht hP hc a)
  have hn := b.num_pos
  have := modeBudget_pos hP
  have := b.vol_pos
  refine (sum_le_sum (s := univ) fun i _ ↦ k.derivative_cost hF ht hP hz hc i a).trans ?_
  simp only [sum_add_distrib,← mul_sum,field_mean_sq hF]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 3))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 3)))
    (mul_le_mul_of_nonneg_left h₃ (by positivity))).trans_eq ?_
  unfold derivativeCost
  field_simp
  ring

theorem FieldTest.current_total (h : Ground b ψ) (hF : RealWave F ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ q ∈ t, c q^2 ≤ green b.side q) :
    (∑ i, dot (k.vector i) (taggedCurrent b.side t c ψ i)) ≤
      b.N * b.volume^2 * taggedCost P := by
  have hh (i : Fin b.N) :
      dot (k.vector i) (taggedCurrent b.side t c ψ i) =
      oscillatorLoad b.side t c * pairing F (k.value i) (fun _ ↦ 1) + ∑ a, k.derivative i a := by
    rw [h.tagged_current_sum hF (k.cut i).obs (k.wave i) t c i,sub_eq_add_neg]
    simp only [FieldTest.derivative,sum_neg_distrib]
  simp only [hh,sum_add_distrib]
  rw [sum_comm (f := k.derivative)]
  refine (add_le_add (k.load_total h hF hl hd ht hP hz hc) (sum_le_sum (s := univ)
    fun a _ ↦ k.derivative_total h hF hl hd ht hP hz hc a)).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,taggedCost]
  ring

end CoulombBEC
