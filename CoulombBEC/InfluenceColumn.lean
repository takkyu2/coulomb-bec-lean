module

public import CoulombBEC.IsolatedFamily
public import CoulombBEC.WeakFourth

/-!
# The sum at one fixed spectator is bounded independently of particle number
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ σ : ℝ} {i j k : Fin N} {X : Torus N}
variable {δ : ℝ} {s : Finset (Fin N × Fin N)} {e f : Fin N × Fin N}

theorem Isolated.reach_at_max (h : Isolated ℓ σ i j X) {l : Fin N}
    (hh : sep ℓ l k X ≤ sep ℓ i k X) : reach ℓ X (i,j) k ≤ 2 * reach ℓ X (i,j) l := by
  by_cases he : l = i
  · subst l
    simpa [reach] using (h.unit_reach k).trans (show (1:ℝ) ≤ 2*1 by norm_num)
  have hc := h.nearest he
  have hs := sep_triangle h.hl i l k X
  have h₁ := h.pos.trans_le hc
  have h₂ : 0 < sep ℓ i k X := by linarith
  have hn : k ≠ i := by
    intro hki
    subst k
    simp [sep,relativeSite] at h₂
  simp only [reach,ite_eq_right he,ite_eq_right hn]
  rw [← mul_div_assoc,div_le_div_iff₀ h₂ h₁,mul_assoc]
  nlinarith [mul_le_mul_of_nonneg_left (show sep ℓ i l X ≤ 2 * sep ℓ i k X by linarith)
    h.pos.le]

namespace FamilyAt

variable (h : FamilyAt ℓ σ δ X s)
include h

theorem roots : Set.InjOn Prod.fst (↑s : Set (Fin N × Fin N)) := by
  rintro ⟨i,j⟩ he ⟨k,l⟩ hf (h' : i = k)
  subst k
  exact Prod.ext rfl ((h _ he).1.unique (h _ hf).1)

theorem sum_roots {u : Fin N → ℝ} (hu : ∀ i, 0 ≤ u i) :
    (∑ e ∈ s, u e.1) ≤ ∑ i, u i := by
  rw [← sum_image h.roots]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ hu i)

theorem column (k : Fin N) : ∑ e ∈ s, influence ℓ X e k ≤ 1536 := by
  have hw (t : Finset (Fin N × Fin N)) (ht : t ⊆ s) (hn : t.Nonempty) :
      ∃ e ∈ t, t.card * reach ℓ X e k^4 ≤ 48 := by
    obtain ⟨e,he,hh⟩ := t.exists_max_image (fun f ↦ sep ℓ f.1 k X) hn
    have hi := (h _ (ht he)).1
    have hj : FamilyAt ℓ σ δ X t := fun f hf ↦ h _ (ht hf)
    refine ⟨e,he,?_⟩
    rw [← nsmul_eq_mul,← sum_const]
    have hz (f) (hf : f ∈ t) : reach ℓ X e k^4 ≤ 16 * reach ℓ X e f.1^4 := by
      refine (pow_le_pow_left₀ (reach_nn hi.hl X e k) (hi.reach_at_max (hh f hf)) 4).trans_eq ?_
      rw [mul_pow]
      norm_num
    refine (sum_le_sum hz).trans ?_
    rw [← mul_sum]
    have hu := (hj.sum_roots (u := fun i ↦ reach ℓ X e i^4) (fun _ ↦ by positivity)).trans
      hi.row_four
    linarith only [hu]
  exact (sum_fifth_weak (by norm_num : (0:ℝ) ≤ 48) zero_le_one
    (fun e he ↦ reach_nn (h _ he).1.hl X e k) (fun e he ↦ (h _ he).1.unit_reach k) hw).trans
      (by norm_num)

end FamilyAt

end CoulombBEC
