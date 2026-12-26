module

public import CoulombBEC.TraceDual

/-!
# Trace evaluation restricted to any subset of equivalent spectator labels
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {E : ℝ} {t : Finset Wave} {u : Wave → Amp b.N}

theorem form_zero_pair (ℓ E : ℝ) (N : ℕ) :
    shiftForm ℓ E (0 : Amp N) 0 = 0 := by
  rw [shiftForm_diag]
  simp [form,kinetic,mass,interaction,pairs,corr]

theorem Bottom.trace_omit (h : Bottom b E) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hu : ∀ p ∈ t, Domain b.side (u p)) (I : Finset (Fin b.N)) {k : Fin b.N}
    (hk : k ∉ I)
    (hs : ∀ i ∉ I, onSites t u i = onSites t u k ∘ relabel (Equiv.swap k i)) (r : ℝ) :
    (2*r - fieldConstant) * mass (onSites t u k) ≤
      shiftForm b.side E (onSites t u k) (onSites t u k) +
        16 * ((I.card:ℝ)+1) * r^2 * sampleLoad b.side t u := by
  classical
  let v (i : Fin b.N) := if i ∈ Iᶜ then onSites t u i else 0
  have hv (i) : Domain b.side (v i) := by
    unfold v
    split_ifs
    · exact sample_domain hu i
    · exact Domain.zero _ _
  have he := h.trace_dual hl hd hu hv r
  let n := (Iᶜ.card : ℝ)
  let M := mass (onSites t u k)
  let D := shiftForm b.side E (onSites t u k) (onSites t u k)
  have l (i) : dot (v i) (onSites t u i) = if i ∈ Iᶜ then M else 0 := by
    by_cases hi : i ∈ Iᶜ
    · simp only [v,ite_eq_left hi,dot_self,M,
        hs i (mem_compl.mp hi),mass_rename]
    · simp only [v,ite_eq_right hi]; simp [dot_eq]
  have m (i) : shiftForm b.side E (v i) (v i) + fieldConstant * mass (v i) =
      if i ∈ Iᶜ then D + fieldConstant * M else 0 := by
    by_cases hi : i ∈ Iᶜ
    · simp only [v,ite_eq_left hi,hs i (mem_compl.mp hi),D,M,shiftForm_diag,
        form_rename,mass_rename]
    · simp only [v,ite_eq_right hi]; simp [form_zero_pair,mass]
  simp only [l,m,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at he
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (Nat.succ_le_of_lt (card_pos.mpr ⟨k,mem_compl.mpr hk⟩ : 0 < Iᶜ.card))
  have hN : (b.N:ℝ) ≤ n * (I.card + 1) := by
    have hh : n + I.card = (b.N:ℝ) := by
      unfold n
      exact_mod_cast (show Iᶜ.card + I.card = b.N by simp)
    nlinarith only [hh,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) I.card)]
  have hz : 0 ≤ sampleLoad b.side t u :=
    sum_nonneg fun p _ ↦ div_nonneg (mass_nonneg _) (profileW_pos _ _).le
  apply (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hn)).mp
  change n * ((2*r-fieldConstant)*M) ≤ n * (D + _)
  unfold n at *
  linear_combination he + 16*r^2*sampleLoad b.side t u * hN

end CoulombBEC
