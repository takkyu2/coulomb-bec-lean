module

public import CoulombBEC.FieldTriangle

/-!
# Uniform sampling of rapidly decaying transfers without a momentum cutoff
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {u : Wave → ℝ} {A P : ℝ} {t : Finset Wave}

def electricScale (b : Box) (A : ℝ) := 4 * A * ((b.N:ℝ)^2 * b.volume * electricCost 2)

theorem Ground.electric_shell (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hA : 0 < A) (hc : FieldDecay b.side A u t) (hP : 1 ≤ P)
    (ht : underRadius b.side (2*P) t) (hs : ∀ q ∈ t, P^2 < energy b.side q) :
    fieldPower t u ψ ≤ (1/(2*P))^2 * electricScale b A := by
  have hp := zero_lt_one.trans_le hP
  have he (q) (hq : q ∈ t) : (u q)^2 ≤ A / P^10 * green b.side q := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    apply le_trans _ (hc q hq).2
    have hh := pow_le_pow_left₀ (sq_nonneg P) (hs q hq).le 5
    rw [← pow_mul] at hh
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  refine (h.electric_scaled hl hd ht (by positivity) (by positivity : 0 < A / P^10) he).trans ?_
  have hv := b.vol_pos
  have hn := b.num_pos
  have hk := electricCost_pos (by norm_num : (0:ℝ) < 2)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (electricCost_growth hP) (by positivity)) (by positivity)) ?_
  unfold electricScale
  field_simp
  linarith only [hP]

theorem Ground.electric_bands (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hA : 0 < A) (n : ℕ) (ht : underRadius b.side (2^n) t) (hc : FieldDecay b.side A u t) :
    fieldPower t u ψ ≤ (2-1/2^n)^2 * electricScale b A := by
  induction n generalizing t with
  | zero =>
    have hs : underRadius b.side 2 t := by
      intro p hp
      have := ht p hp
      norm_num at this ⊢
      linarith
    refine (h.electric_scaled hl hd hs (by norm_num) hA (fun p hp ↦ (hc p hp).1)).trans ?_
    have hk := electricCost_pos (by norm_num : (0:ℝ) < 2)
    have hv := b.vol_pos
    unfold electricScale
    norm_num
    nlinarith [show 0 ≤ A * ((b.N:ℝ)^2 * b.volume * electricCost 2) by positivity]
  | succ n ih =>
    let P : ℝ := 2^n
    let s := t.filter fun p ↦ energy b.side p ≤ P^2
    let r := t.filter fun p ↦ ¬ energy b.side p ≤ P^2
    have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
    have hp := zero_lt_one.trans_le hP
    have hst : s ⊆ t := filter_subset _ _
    have hrt : r ⊆ t := filter_subset _ _
    have hs := ih (t := s) (fun p hp ↦ (mem_filter.mp hp).2) (hc.mono hst)
    have hr := h.electric_shell hl hd hA (hc.mono hrt) hP (fun p hp ↦ by
      simpa only [pow_succ',P] using ht p (hrt hp)) (fun p hp ↦ lt_of_not_ge (mem_filter.mp hp).2)
    have he : s ∪ r = t := filter_union_filter_not_eq _ _
    have hh : Disjoint s r := disjoint_left.mpr fun _ a b ↦
      (mem_filter.mp b).2 (mem_filter.mp a).2
    have ha : 0 < 2-1/P := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
    have hi := field_triangle h.1 hh ha (by positivity : 0 < 1/(2*P)) hs hr
    rw [he,show 2-1/P+1/(2*P) = 2-1/2^(n+1) by rw [pow_succ']; unfold P; ring] at hi
    exact hi

theorem Ground.electric_tail (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hA : 0 < A) (hc : FieldDecay b.side A u t) :
    fieldPower t u ψ ≤ 4 * electricScale b A := by
  obtain ⟨n,hn⟩ := field_exists_dyadic b.side t
  have hr : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hu : 1/(2:ℝ)^n ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using hr)
  have hl' : 0 ≤ 1/(2:ℝ)^n := by positivity
  have := b.vol_pos
  have := electricCost_pos (by norm_num : (0:ℝ) < 2)
  apply (h.electric_bands hl hd hA n hn hc).trans
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by unfold electricScale; positivity)

end CoulombBEC
