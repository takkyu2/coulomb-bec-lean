module

public import CoulombBEC.Parseval

/-!
# Testing a form-bounded functional on finite spectral sums
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {S : Set (Amp b.N)} {ψ : Amp b.N}

def superpose (s : Finset S) (c : S → ℝ) := ∑ i ∈ s, c i • i.val

theorem Family.superDomain (hs : Family b S) (s : Finset S) (c : S → ℝ) :
    Domain b.side (superpose s c) :=
  Domain.sum _ fun i _ ↦ (hs.eigen i).1.scalar _

theorem Family.superBoson (hs : Family b S) (s : Finset S) (c : S → ℝ) :
    Boson (superpose s c) :=
  Boson.sum _ fun i _ ↦ (hs.eigen i).2.1.scalar _

theorem Family.superDot (hs : Family b S) (s : Finset S) (c : S → ℝ) (i : S) (hi : i ∈ s) :
    dot i.val (superpose s c) = c i := by
  rw [superpose,dot_sum _ (hs.eigen i).1 (fun j _ ↦ (hs.eigen j).1.scalar _),sum_eq_single i]
  · rw [dot_mul,dot_self,(hs.eigen i).2.2.1,mul_one]
  · intro j _ hji
    rw [dot_mul,hs.orth hji.symm,mul_zero]
  exact fun hni ↦ (hni hi).elim

theorem Family.superForm (hs : Family b S) (s : Finset S) (c : S → ℝ) (ψ : Amp b.N) :
    shiftForm b.side (form b.side ψ) (superpose s c) (superpose s c) =
      ∑ i ∈ s, gap b ψ i.val * c i ^ 2 := by
  have hd := hs.superDomain s c
  have hb := hs.superBoson s c
  conv_lhs => arg 4; unfold superpose
  rw [shiftForm_sum _ b.side_pos hd (fun i _ ↦ (hs.eigen i).1.scalar _)]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [shiftForm_mul,shiftForm_swap,(hs.eigen i).pairing _ _ hd hb,hs.superDot s c i hi,gap]
  ring

theorem dual_spectral (h : Ground b ψ) (hs : Family b S) {C : ℝ} (hC : 0 ≤ C)
    (L : Amp b.N → ℝ)
    (hL : ∀ (s : Finset S) (c : S → ℝ), L (superpose s c) = ∑ i ∈ s, c i * L i.val)
    (hb : ∀ z, Domain b.side z → L z ^ 2 ≤ shiftForm b.side (form b.side ψ) z z * C) :
    Summable (fun i : S ↦ L i.val ^ 2 / gap b ψ i.val) ∧
      ∑' i : S, L i.val ^ 2 / gap b ψ i.val ≤ C := by
  let c (i : S) := L i.val / gap b ψ i.val
  let v (i : S) := L i.val ^ 2 / gap b ψ i.val
  have hn (i : S) : 0 ≤ v i := div_nonneg (sq_nonneg _) (h.gap_nonneg hs i)
  have hu (s : Finset S) : ∑ i ∈ s, v i ≤ C := by
    have hx := hb _ (hs.superDomain s c)
    rw [hL s c,hs.superForm] at hx
    have he (i : S) : c i * L i.val = v i := by unfold c v; ring
    have hd (i : S) : gap b ψ i.val * c i ^ 2 = v i := by
      by_cases he : gap b ψ i.val = 0
      · simp [v,c,he]
      · unfold v c
        field_simp
    simp only [he,hd] at hx
    by_contra! hc
    nlinarith only [hx,mul_pos (hC.trans_lt hc) (sub_pos.mpr hc)]
  exact ⟨summable_of_sum_le hn hu,Real.tsum_le_of_sum_le hn hu⟩

end CoulombBEC
