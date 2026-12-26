module

public import CoulombBEC.Separation

/-!
# A finite weak fourth-power estimate gives summability of the fifth power
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {ι : Type*} {s : Finset ι} {u : ι → ℝ} {C L : ℝ}

theorem sum_fifth_weak (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hn : ∀ i ∈ s, 0 ≤ u i) (hu : ∀ i ∈ s, u i ≤ L)
    (hw : ∀ t ⊆ s, t.Nonempty → ∃ i ∈ t, t.card * u i ^ 4 ≤ C) :
    ∑ i ∈ s, u i ^ 5 ≤ 32*C*L := by
  classical
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    by_cases hs : ∀ i ∈ s, u i ≤ 0
    · have he := sum_eq_zero (s := s) (f := fun i ↦ u i ^ 5) fun i hi ↦ by
        rw [le_antisymm (hs i hi) (hn i hi),zero_pow (by decide : 5 ≠ 0)]
      rw [he]
      positivity
    push Not at hs
    obtain ⟨a,ha,hp⟩ := hs
    obtain ⟨b,hb,hmax⟩ := s.exists_max_image u ⟨a,ha⟩
    have ht := hp.trans_le (hmax a ha)
    have hh := hu b hb
    let r := s.filter (fun i ↦ u i ≤ u b/2)
    let t := s.filter (fun i ↦ ¬ u i ≤ u b/2)
    have hrt : r ⊂ s := by
      refine ⟨filter_subset _ _,fun he ↦ ?_⟩
      linarith [(mem_filter.mp (he hb)).2]
    have hm := ih r hrt (L := u b/2) (by positivity) (fun i hi ↦ hn i (hrt.1 hi))
      (fun i hi ↦ (mem_filter.mp hi).2)
      (fun v hv ↦ hw v (Subset.trans hv hrt.1))
    have hts : t ⊆ s := filter_subset _ _
    obtain ⟨i,hi,he⟩ := hw t hts ⟨b,mem_filter.mpr ⟨hb,by linarith⟩⟩
    have hf := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ u b/2)
      (le_of_not_ge (mem_filter.mp hi).2) 4) (Nat.cast_nonneg (α := ℝ) t.card)).trans he
    have hk : ∑ i ∈ t, u i^5 ≤ 16*C*u b := by
      refine (sum_le_sum (s := t) (fun i hi ↦ pow_le_pow_left₀ (hn i (hts hi))
        (hmax i (hts hi)) 5)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      linear_combination 16 * u b * hf
    rw [← sum_filter_add_sum_filter_not s (fun i ↦ u i ≤ u b/2)]
    refine (add_le_add hm hk).trans ?_
    nlinarith

end CoulombBEC
