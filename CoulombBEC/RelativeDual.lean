module

public import CoulombBEC.SuperFrame
public import CoulombBEC.CorrectedSpread

/-!
# Inverse-energy Bessel inequality for arbitrary physical vector fields
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {S : Set (Amp b.N)} {ψ : Amp b.N}

theorem inverseExpense_super (h : Ground b ψ) (hs : Family b S) {C : ℝ} (hC : 0 ≤ C)
    (L : S → ℝ) (hb : ∀ (s : Finset S) (c : S → ℝ),
      (∑ i ∈ s, c i * L i)^2 ≤ (∑ i ∈ s, gap b ψ i.val * c i ^ 2)*C) :
    inverseExpense b ψ S L C := by
  let c (i : S) := L i / gap b ψ i.val
  let v (i : S) := L i ^ 2 / gap b ψ i.val
  have hn (i : S) : 0 ≤ v i := div_nonneg (sq_nonneg _) (h.gap_nonneg hs i)
  have hu (s : Finset S) : ∑ i ∈ s, v i ≤ C := by
    have hx := hb s c
    have he (i : S) : c i * L i = v i := by unfold c v; ring
    have hd (i : S) : gap b ψ i.val * c i ^ 2 = v i := by
      by_cases he : gap b ψ i.val = 0
      · simp [v,c,he]
      · unfold v c
        field_simp
    simp only [he,hd] at hx
    by_contra! hc
    nlinarith only [hx,mul_pos (hC.trans_lt hc) (sub_pos.mpr hc)]
  exact ⟨summable_of_sum_le hn hu,Real.tsum_le_of_sum_le hn hu⟩

namespace WaveFrame

variable (A : WaveFrame b.side ψ)

def fluxFunctional {z : Amp b.N} (B : WaveFrame b.side z) (V : Axis b.N → FieldFn b.N) :=
  ∑ a, wavePair (A.rel B a) (V a)

theorem bessel (h : Ground b ψ) (hs : Family b S) (B : ∀ i : S, WaveFrame b.side i.val)
    {V : Axis b.N → FieldFn b.N} (hv : ∀ a, MemLp (V a) 2 volume) :
    inverseExpense b ψ S (fun i => (A.fluxFunctional (B i) V).re)
      (∑ a, normSq (V a)) := by
  refine inverseExpense_super h hs (sum_nonneg fun _ _ ↦ normSq_nn _) _ ?_
  intro s c
  have he : A.fluxFunctional (superFrame s c B) V =
      ∑ i ∈ s, (c i:ℂ) * A.fluxFunctional (B i) V := by
    simp only [fluxFunctional,superFrame_rel,mul_sum]
    rw [sum_comm (s := s)]
    exact sum_congr rfl fun a _ ↦ superField_pair s c (hv a)
      (fun i ↦ ((A.rel_form (B i) h (hs.eigen i).1).1 a))
  have hm := A.flux_vec_bound (superFrame s c B) h (hs.superDomain s c) hv
  erw [hs.superForm s c ψ] at hm
  have hk := (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm
    (A.fluxFunctional (superFrame s c B) V)) 2).trans hm
  rw [sq_abs,he] at hk
  simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hk

end WaveFrame

end CoulombBEC
