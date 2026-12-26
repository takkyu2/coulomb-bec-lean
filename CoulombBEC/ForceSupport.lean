module

public import CoulombBEC.ForceWindow

/-!
# The zero-frequency term and the off-diagonal force multiplier
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ℓ P : ℝ} {p q : Wave}

def waveBall (b : Box) (P : ℝ) :=
  (energy_sublevel_finite b.side_pos (P^2)).toFinset

@[simp] theorem waveBall_mem (b : Box) (P : ℝ) (q : Wave) :
    q ∈ waveBall b P ↔ energy b.side q ≤ P^2 := by simp [waveBall]

def forceBand (b : Box) (P : ℝ) (p : Wave) :=
  waveBall b P ∪ (waveBall b P).image (fun q ↦ p-q)

@[simp] theorem band_iff (b : Box) (P : ℝ) (p q : Wave) :
    q ∈ forceBand b P p ↔ energy b.side q ≤ P^2 ∨ energy b.side (p-q) ≤ P^2 := by
  rw [forceBand,mem_union,waveBall_mem,mem_image]
  refine or_congr_right ?_
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [sub_sub_cancel]
    exact (waveBall_mem _ _ _).mp hu
  exact fun h ↦ ⟨p-q,(waveBall_mem _ _ _).mpr h,sub_sub_cancel _ _⟩

theorem band_zero (b : Box) (P : ℝ) (p : Wave) : 0 ∈ forceBand b P p :=
  (band_iff _ _ _ _).mpr (Or.inl (by simp [sq_nonneg]))

theorem band_p (b : Box) (P : ℝ) (p : Wave) : p ∈ forceBand b P p :=
  (band_iff _ _ _ _).mpr (Or.inr (by simp [sq_nonneg]))

theorem band_flip (hq : q ∈ forceBand b P p) : p-q ∈ forceBand b P p := by
  simpa only [band_iff,sub_sub_cancel,or_comm] using hq

theorem band_small (hp : energy b.side p ≤ P^2) (hq : q ∈ forceBand b P p) :
    energy b.side q ≤ 4 * P^2 := by
  rcases (band_iff _ _ _ _).mp hq with h|h
  · linarith [sq_nonneg P]
  have he := energy_para b.side p (p-q)
  rw [sub_sub_cancel] at he
  linarith only [hp,h,he,energy_nonneg b.side (p+(p-q))]

def forceSlope (ℓ P : ℝ) (p : Wave) (a : Fin 3) (q : Wave) :=
  forceCoeff ℓ P p q * (((q-p) a:ℝ) * mesh ℓ)

theorem forceSlope_bound (hP : 0 < P) (hp : energy b.side p ≤ P^2)
    (a : Fin 3) (hq : q ∈ (forceBand b P p).erase 0) :
    forceSlope b.side P p a q ^ 2 ≤ 130 * energy b.side p ^ 2 * green b.side q := by
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  by_cases he : p-q = 0
  · obtain rfl := sub_eq_zero.mp he
    simp only [forceSlope,sub_self,Pi.zero_apply,Int.cast_zero,zero_mul,mul_zero,sq (0:ℝ)]
    exact mul_nonneg (by positivity) (green_nonneg _ _)
  have hv : (((q-p) a:ℝ) * mesh b.side)^2 ≤ energy b.side (p-q) := by
    rw [← energy_neg,neg_sub,energy_components]
    exact single_le_sum (f := fun k ↦ (((q-p) k:ℝ) * mesh b.side)^2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ a)
  rw [forceSlope,mul_pow,green,← mul_div_assoc,mul_one,
    le_div_iff₀ (energy_pos b.side_pos hne)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv
    (sq_nonneg _)) (energy_nonneg _ _)) ?_
  refine le_trans (le_of_eq ?_) (forceCoeff_bound b.side_pos hP hne he (band_small hp hq)
    (band_small hp (band_flip hq)))
  ring

end CoulombBEC
