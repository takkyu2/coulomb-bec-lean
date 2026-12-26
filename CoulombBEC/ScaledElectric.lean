module

public import CoulombBEC.BandScaling

/-!
# Dyadic summation in the dilated spectral variable
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {p q : Wave} {R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave}

theorem Ground.dilated_bands (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hr : 1 ≤ r) (hA : 0 < A) (n : ℕ) (ht : underRadius (r*b.side) (2^n) t) (hc : FieldDecay (r*b.side) A u t) :
    fieldPower t u ψ ≤ (2-1/2^n)^2 * dilatedScale b r A := by
  induction n generalizing t with
  | zero =>
    have hs : underRadius (r*b.side) (2*1) t := by
      intro p hp
      have := ht p hp
      norm_num at this ⊢
      linarith
    refine (h.dilated_power hl hd hr le_rfl hs hA.le (fun p hp ↦ (hc p hp).1)).trans ?_
    have hk := sampleRate_pos (zero_lt_one.trans_le hr)
    have hv := b.vol_pos
    unfold dilatedScale
    norm_num
    nlinarith [show 0 ≤ A * ((b.N:ℝ)^2 * b.volume * sampleRate r) by positivity]
  | succ n ih =>
    let P : ℝ := 2^n
    let s := t.filter fun p ↦ energy (r*b.side) p ≤ P^2
    let outsideSet := t.filter fun p ↦ ¬ energy (r*b.side) p ≤ P^2
    have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
    have hp := zero_lt_one.trans_le hP
    have hst : s ⊆ t := filter_subset _ _
    have hrt : outsideSet ⊆ t := filter_subset _ _
    have hs := ih (t := s) (fun p hp ↦ (mem_filter.mp hp).2) (hc.mono hst)
    have hr := h.dilated_shell hl hd hr hA (hc.mono hrt) hP (fun p hp ↦ by
      simpa only [pow_succ',P] using ht p (hrt hp)) (fun p hp ↦ lt_of_not_ge (mem_filter.mp hp).2)
    have he : s ∪ outsideSet = t := filter_union_filter_not_eq _ _
    have hh : Disjoint s outsideSet := disjoint_left.mpr fun _ a b ↦
      (mem_filter.mp b).2 (mem_filter.mp a).2
    have ha : 0 < 2-1/P := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
    have hi := field_triangle h.1 hh ha (by positivity : 0 < 1/(2*P)) hs hr
    rw [he,show 2-1/P+1/(2*P) = 2-1/2^(n+1) by rw [pow_succ']; unfold P; ring] at hi
    exact hi

theorem Ground.dilated_tail (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hr : 1 ≤ r) (hA : 0 < A) (hc : FieldDecay (r*b.side) A u t) :
    fieldPower t u ψ ≤ 4 * dilatedScale b r A := by
  obtain ⟨n,hn⟩ := field_exists_dyadic (r*b.side) t
  have hrn : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hu : 1/(2:ℝ)^n ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using hrn)
  have hl' : 0 ≤ 1/(2:ℝ)^n := by positivity
  have := b.vol_pos
  have := sampleRate_pos (zero_lt_one.trans_le hr)
  apply (h.dilated_bands hl hd hr hA n hn hc).trans
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by unfold dilatedScale; positivity)

end CoulombBEC
