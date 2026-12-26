module

public import CoulombBEC.CellCount

/-!
# Real packets assembled by a symmetric sum of translates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ι : Type} {ℓ : ℝ}

def pairMod (z : Site) (p : Wave) := 2 * (waveFn p z).re
def modSum (s : Finset ι) (z : ι → Site) (p : Wave) := ∑ j ∈ s, pairMod (z j) p
def gridLaw (ℓ a : ℝ) (s : Finset ι) (z : ι → Site) (p : Wave) :=
  cellLaw ℓ p * (a * modSum s z p)

def gridAmp (ℓ a : ℝ) (s : Finset ι) (z : ι → Site) (i : Fin N) :=
  trigSum (cellSet ℓ) (kick i) (gridLaw ℓ a s z)

def gridJet (ℓ a : ℝ) (s : Finset ι) (z : ι → Site) (i : Fin N) :=
  packetJet ℓ (cellSet ℓ) (kick i) (gridLaw ℓ a s z)

theorem cell_real (ℓ : ℝ) (i : Fin N) (X : Torus N) :
    cellAmp ℓ i X = (‖cellAmp ℓ i X‖:ℂ) := by
  unfold cellAmp cellSet cellLaw
  rw [offset_trig,Complex.conj_mul',← Complex.ofReal_pow]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

theorem mod_phase (p : Wave) (i : Fin N) (X : Torus N) (z : Site) :
    (pairMod z p:ℂ) * character (-kick i p) X =
      character (-kick i p) (X - place i z) + character (-kick i p) (X + place i z) := by
  rw [pairMod,← Complex.add_conj,← kick_neg,character_kick,character_kick,character_kick,
    sub_eq_add_neg,site_add,site_add,site_place]
  have he : site (-place i z) i = -z := by change -site (place i z) i = -z; rw [site_place]
  rw [he,wave_translate,wave_translate,wave_inv,wave_neg p z,Complex.conj_conj]
  ring

theorem mod_packet (ℓ a : ℝ) (s : Finset ι) (z : ι → Site) (i : Fin N) (X : Torus N)
    (w : Wave → ℝ) :
    trigSum (cellSet ℓ) (kick i) (fun p ↦ gridLaw ℓ a s z p * w p) X =
      (a:ℂ) * ∑ j ∈ s, (trigSum (cellSet ℓ) (kick i) (fun p ↦ cellLaw ℓ p * w p)
          (X - place i (z j)) +
        trigSum (cellSet ℓ) (kick i) (fun p ↦ cellLaw ℓ p * w p) (X + place i (z j))) := by
  simp only [trigSum,gridLaw,modSum,Complex.ofReal_mul,Complex.ofReal_sum,← sum_add_distrib]
  rw [sum_comm (s := s),mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [sum_mul,mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← mul_add,← mod_phase]
  ring

def pairAmp (ℓ : ℝ) (i : Fin N) (X : Torus N) (z : Site) :=
  ‖cellAmp ℓ i (X - place i z)‖ + ‖cellAmp ℓ i (X + place i z)‖

theorem pairAmp_nn (ℓ : ℝ) (i : Fin N) (X : Torus N) (z : Site) : 0 ≤ pairAmp ℓ i X z :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem grid_formula (ℓ a : ℝ) (s : Finset ι) (z : ι → Site) (i : Fin N) (X : Torus N) :
    gridAmp ℓ a s z i X = (↑(a * ∑ j ∈ s, pairAmp ℓ i X (z j)):ℂ) := by
  have h := mod_packet ℓ a s z i X (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [gridAmp,h,Complex.ofReal_mul,Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [pairAmp,Complex.ofReal_add,← cell_real,← cell_real]
  rfl

theorem grid_norm (ℓ : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (s : Finset ι) (z : ι → Site) (i : Fin N) (X : Torus N) :
    ‖gridAmp ℓ a s z i X‖ = a * ∑ j ∈ s, pairAmp ℓ i X (z j) := by
  rw [grid_formula,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg ha (sum_nonneg fun j _ ↦ pairAmp_nn _ _ _ _))]

end CoulombBEC
