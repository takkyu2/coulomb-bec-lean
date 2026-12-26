module

public import CoulombBEC.MomentumRules

/-!
# The scalar commutator term as a differentiated divergence
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {X : Torus N} {W Z : VectorWave N} {ι : Type*} {s : Finset ι}

def compress (ℓ : ℝ) (W : VectorWave N) (c : Axis N) :=
  ∑ a, ∑ k, pD ℓ c (pD ℓ k (pD ℓ k (pD ℓ a (W a))))

def divP (ℓ : ℝ) (W : VectorWave N) := ∑ a, pD ℓ a (W a)
def traceP (ℓ : ℝ) (F : FieldFn N) := ∑ k, pD ℓ k (pD ℓ k F)

theorem compress_div (hl : 0 < ℓ) (h : ∀ a, BoxSmooth ℓ (W a)) (c : Axis N) :
    compress ℓ W c = pD ℓ c (traceP ℓ (divP ℓ W)) := by
  have hm (a) (_ : a ∈ univ) := (h a).p a
  have hd : BoxSmooth ℓ (divP ℓ W) := BoxSmooth.sum hm
  rw [traceP,BoxSmooth.p_sum (fun k _ ↦ (hd.p k).p k) hl,compress,sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [divP,BoxSmooth.p_sum hm hl,
    BoxSmooth.p_sum (fun a ha ↦ (hm a ha).p k) hl,
    BoxSmooth.p_sum (fun a ha ↦ ((hm a ha).p k).p k) hl]

theorem StrainJet.compression (v : StrainJet ℓ N) (hl : 0 < ℓ)
    (hv : ∀ a, BoxSmooth ℓ (v.val a)) (c : Axis N) :
    pD ℓ c v.scalar = compress ℓ v.val c := by
  have ht (a k) : BoxSmooth ℓ (v.ddd a a k) := by
    rw [v.third_eq]
    exact (((hv a).p a).p k).p k
  rw [scalar,BoxSmooth.p_sum (fun a _ ↦ BoxSmooth.sum (fun k _ ↦ ht a k)) hl]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [BoxSmooth.p_sum (fun k _ ↦ ht a k) hl]
  exact sum_congr rfl fun k _ ↦ by rw [v.third_eq]

theorem compress_add (hl : 0 < ℓ) (h : ∀ a, BoxSmooth ℓ (W a)) (g : ∀ a, BoxSmooth ℓ (Z a))
    (c : Axis N) : compress ℓ (W+Z) c = compress ℓ W c + compress ℓ Z c := by
  simp only [compress,Pi.add_apply,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun k _ ↦ ?_
  rw [(h a).p_add (g a) hl,((h a).p a).p_add ((g a).p a) hl,
    (((h a).p a).p k).p_add (((g a).p a).p k) hl,
    ((((h a).p a).p k).p k).p_add ((((g a).p a).p k).p k) hl]

theorem compress_congr (he : ∀ a, W a =ᶠ[𝓝 X] Z a) (ℓ : ℝ) (c : Axis N) :
    compress ℓ W c =ᶠ[𝓝 X] compress ℓ Z c :=
  sum_locally fun a _ ↦ sum_locally fun k _ ↦
    pD_congr (pD_congr (pD_congr (pD_congr (he a) ℓ a) ℓ k) ℓ k) ℓ c

theorem compress_zero (he : ∀ a, W a =ᶠ[𝓝 X] 0) (ℓ : ℝ) (c : Axis N) :
    compress ℓ W c X = 0 := by
  rw [(compress_congr (Z := 0) he ℓ c).eq_of_nhds]
  simp [compress]

theorem compression_sum (hl : 0 < ℓ) {V : ι → VectorWave N} (hv : ∀ i a, BoxSmooth ℓ (V i a))
    (s : Finset ι) (c : Axis N) :
    pD ℓ c (StrainJet.combine s (fun i ↦ vectorJet hl (V i) (hv i))).scalar =
      ∑ i ∈ s, compress ℓ (V i) c := by
  simp only [StrainJet.scalar,StrainJet.combine,vectorJet,compress]
  have ht (a k i) (_ : i ∈ s) := (((hv i a).p a).p k).p k
  rw [BoxSmooth.p_sum (fun a _ ↦ BoxSmooth.sum
    (fun k _ ↦ BoxSmooth.sum (ht a k))) hl,sum_comm (s := s)]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [BoxSmooth.p_sum (fun k _ ↦ BoxSmooth.sum (ht a k)) hl,sum_comm (s := s)]
  exact sum_congr rfl fun k _ ↦ BoxSmooth.p_sum (ht a k) hl c

end CoulombBEC
