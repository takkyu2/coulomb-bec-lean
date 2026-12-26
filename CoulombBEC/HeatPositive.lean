module

public import CoulombBEC.Gaussian
public import CoulombBEC.FiniteCore

/-!
# Positivity of pair heat kernels by separation of the spectator variables
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

variable {N : ℕ} {ℓ t : ℝ}

theorem equal_fibers_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (r : α → β) (u : α → ℝ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, if r x = r y then u x * u y else 0 := by
  have he : (∑ z ∈ s.image r, (∑ x ∈ s, if r x = z then u x else 0)^2) =
      ∑ x ∈ s, ∑ y ∈ s, if r x = r y then u x * u y else 0 := by
    simp only [sq,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_eq_single_of_mem (r x) (mem_image_of_mem r hx)]
    · by_cases hr : r x = r y
      · simp [hr]
      · simp [hr, Ne.symm hr]
    · intro z _ hz
      simp [Ne.symm hz]
  rw [← he]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

theorem pair_heat_nonneg (hℓ : 0 < ℓ) (ht : 0 < t)
    (s : Finset (Config N)) (i j : Fin N) (f : Amp N) :
    0 ≤ pairMatrix s (heat ℓ t) i j f f := by
  let M (x y : Config N) (c : Wave) := if spectator i j x = spectator i j y then
    (packet ℓ t (x i) c * f x) * (packet ℓ t (y i) c * f y) else 0
  have hh (x y : Config N) : HasSum (M x y)
      ((if spectator i j x = spectator i j y then
      heat ℓ t (y i - x i) * (f x * f y) else 0) * partitionZ ℓ t) := by
    by_cases he : spectator i j x = spectator i j y
    · simp only [M,he,↓reduceIte]
      convert (packet_overlap hℓ ht (x i) (y i)).mul_right (f x * f y) using 1
      · ext c
        ring
      · ring
    · simp [M,he]
  have hs := hasSum_sum (s := s) fun x _ ↦ hasSum_sum (s := s) fun y _ ↦ hh x y
  simp only [← sum_mul] at hs
  apply nonneg_of_mul_nonneg_left _ (partitionZ_pos hℓ ht)
  rw [pairMatrix, ← hs.tsum_eq]
  exact tsum_nonneg (fun c ↦ equal_fibers_nonneg s (spectator i j) (fun x ↦ packet ℓ t (x i) c * f x))

/-- Difference between bare and smeared kernels with the zero mode filled in. -/
def integratedHeat (ℓ t : ℝ) (p : Wave) :=
  if p = 0 then t else green ℓ p - smoothGreen ℓ t p

theorem integratedHeat_deriv (hℓ : 0 < ℓ) (p : Wave) (t : ℝ) :
    HasDerivAt (fun u ↦ integratedHeat ℓ u p) (heat ℓ t p) t := by
  by_cases hp : p = 0
  · simp [hp,integratedHeat,hasDerivAt_id']
  simp only [integratedHeat,ite_eq_right hp,smoothGreen,heat]
  have hd := ((((hasDerivAt_id' t).neg.mul_const (energy ℓ p)).exp).mul_const
    (green ℓ p)).const_sub (green ℓ p)
  convert hd using 1
  simp only [Pi.neg_apply]
  unfold green
  have := energy_pos hℓ hp
  field_simp

theorem pair_integrated_deriv (hℓ : 0 < ℓ) (t : ℝ)
    (s : Finset (Config N)) (i j : Fin N) (f : Amp N) :
    HasDerivAt (fun u ↦ pairMatrix s (integratedHeat ℓ u) i j f f)
      (pairMatrix s (heat ℓ t) i j f f) t := by
  unfold pairMatrix
  refine HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.fun_sum fun y _ ↦ ?_
  by_cases he : spectator i j x = spectator i j y
  · simp only [he,↓reduceIte]
    exact (integratedHeat_deriv hℓ _ _).mul_const _
  · simp [he,hasDerivAt_const]

theorem pair_integrated_nonneg (hℓ : 0 < ℓ) (ht : 0 ≤ t)
    (s : Finset (Config N)) (i j : Fin N) (f : Amp N) :
    0 ≤ pairMatrix s (integratedHeat ℓ t) i j f f := by
  let g (u : ℝ) := pairMatrix s (integratedHeat ℓ u) i j f f
  have hd (u : ℝ) := pair_integrated_deriv hℓ u s i j f
  have hm : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [interior_Ici] at hu
    rw [show deriv g u = _ from (hd u).deriv]
    exact pair_heat_nonneg hℓ hu s i j f
  have hz : g 0 = 0 := by simp [g,pairMatrix,integratedHeat,smoothGreen]
  exact hz.ge.trans (hm (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) ht ht)

end CoulombBEC
