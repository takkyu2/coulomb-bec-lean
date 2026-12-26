module

public import CoulombBEC.OffsetLaw

/-!
# The offset packet is a squared modulus, including its exact momentum derivative
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] {ℓ M K L : ℝ} {N : ℕ}

def seedValue (v : ι → Wave) (c : ι → ℝ) (i : Fin N) (X : Torus N) :=
  ∑ j, (c j:ℂ) * character (-kick i (v j)) X

def seedD (ℓ : ℝ) (v : ι → Wave) (c : ι → ℝ) (i : Fin N) (a : Axis N) (X : Torus N) :=
  ∑ j, (c j:ℂ) * component ℓ (kick i (v j)) a * character (-kick i (v j)) X

theorem offset_complex (v : ι → Wave) (c : ι → ℝ) (g : Wave → ℂ) :
    ∑ p ∈ offsets v, (offsetLaw v c p:ℂ) * g p =
    ∑ j, ∑ k, (c k:ℂ) * c j * g (v k - v j) := by
  simpa only [Complex.real_smul,Complex.ofReal_mul] using offset_sum (v := v) (c := c) g

theorem offset_phase (i : Fin N) (X : Torus N) (p q : Wave) :
    character (-kick i (p-q)) X =
      character (-kick i p) X * conj (character (-kick i q) X) := by
  rw [sub_eq_add_neg,kick_add,kick_neg,neg_add,character_add,← character_neg]

theorem offset_trig (v : ι → Wave) (c : ι → ℝ) (i : Fin N) (X : Torus N) :
    trigSum (offsets v) (kick i) (offsetLaw v c) X =
      conj (seedValue v c i X) * seedValue v c i X := by
  rw [trigSum,offset_complex v c (fun p ↦ character (-kick i p) X)]
  simp only [seedValue,map_sum,map_mul,Complex.conj_ofReal,sum_mul,offset_phase]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

theorem offset_jet (ℓ : ℝ) (v : ι → Wave) (c : ι → ℝ)
    (i : Fin N) (a : Axis N) (X : Torus N) :
    packetJet ℓ (offsets v) (kick i) (offsetLaw v c) a X =
      conj (seedValue v c i X) * seedD ℓ v c i a X -
      conj (seedD ℓ v c i a X) * seedValue v c i X := by
  simp only [packetJet,trigSum,Complex.ofReal_mul,mul_assoc]
  rw [offset_complex v c (fun p ↦ (component ℓ (kick i p) a:ℂ) * character (-kick i p) X)]
  have hk (x y) : kick i (x-y) = kick i x - kick i y := by
    simp only [sub_eq_add_neg,kick_add,kick_neg]
  simp only [seedD,seedValue,map_sum,map_mul,Complex.conj_ofReal,
    sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [offset_phase,hk,component_sub,Complex.ofReal_sub]
  ring

theorem Seed.selection {v : ι → Wave} {c : ι → ℝ} (h : Seed ℓ M K v c)
    (i : Fin N) (X : Torus N)
    (hd : ∑ a, ‖seedD ℓ v c i a X‖^2 ≤ L * ‖seedValue v c i X‖^2) :
    selectionEnergy ℓ (offsets v) (kick i) (offsetLaw v c) X ≤
      (8*L+K) * ‖trigSum (offsets v) (kick i) (offsetLaw v c) X‖^2 := by
  have he (a) : ‖packetJet ℓ (offsets v) (kick i) (offsetLaw v c) a X‖^2 ≤
      4*‖seedValue v c i X‖^2 * ‖seedD ℓ v c i a X‖^2 := by
    rw [offset_jet]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans_eq ?_
    simp only [norm_mul,Complex.norm_conj]
    ring
  have hh := sum_le_sum (s := univ) fun a _ ↦ he a
  rw [← mul_sum] at hh
  have hs := hh.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [selectionEnergy,jetEnergy,offset_trig,norm_mul,Complex.norm_conj]
  linear_combination 2*hs + (‖seedValue v c i X‖ * ‖seedValue v c i X‖)^2 * h.spread i

end CoulombBEC
