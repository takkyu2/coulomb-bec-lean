module

public import CoulombBEC.Expansion
public import CoulombBEC.Attenuated

/-!
# Conditioning a Fourier polynomial on a single labelled position
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

variable {N : ℕ} {L ε : ℝ} {s : Finset (Config N)} {f : Amp N}

def sliceWaves (s : Finset (Config N)) (i : Fin N) := s.image (fun x ↦ x i)

def sliceCoeff (s : Finset (Config N)) (f : Amp N) (i : Fin N) (X : Torus N) (p : Wave) :=
  expansion (s.filter (fun x ↦ x i = p)) (fun x ↦ x - kick i (x i)) f X

theorem slice_wave (i : Fin N) (X : Torus N) (r : Site) :
    wavePoly (sliceWaves s i) (sliceCoeff s f i X) r =
    expansion s id f (replace X i r) := by
  unfold wavePoly sliceWaves
  refine sum_image' (fun x ↦ (f x : ℂ) * character x (replace X i r)) fun x _ ↦ ?_
  rw [sliceCoeff,expansion,sum_mul]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [character_replace,(mem_filter.mp hy).2,mul_assoc]

theorem slice_continuous (s : Finset (Config N)) (f : Amp N) (i : Fin N) (p : Wave) :
    Continuous (fun X ↦ sliceCoeff s f i X p) := expansion_continuous _ _ _

theorem slice_int (s : Finset (Config N)) (f : Amp N) (i : Fin N) (p : Wave) :
    (∫ X, ‖sliceCoeff s f i X p‖^2) = ∑ x ∈ s with x i = p, f x ^ 2 := by
  unfold sliceCoeff
  apply expansion_inj
  intro x hx y hy he
  simp only [(mem_filter.mp hx).2,(mem_filter.mp hy).2] at he
  exact sub_left_inj.mp he

def sliceCost (L : ℝ) (s : Finset (Config N)) (f : Amp N) (i : Fin N) (X : Torus N) :=
  waveBudget L (sliceWaves s i) (sliceCoeff s f i X)

theorem cost_continuous (L : ℝ) (s : Finset (Config N)) (f : Amp N) (i : Fin N) :
    Continuous (sliceCost L s f i) :=
  continuous_finsetSum _ fun p _ ↦ continuous_const.mul ((slice_continuous s f i p).norm.pow 2)

theorem cost_int (L : ℝ) (s : Finset (Config N)) (f : Amp N) (i : Fin N) :
    (∫ X, sliceCost L s f i X) = ∑ x ∈ s, (32 * energy L (x i) + 8 * energy L (x i)^2) * f x ^ 2 := by
  unfold sliceCost waveBudget sliceWaves
  rw [integral_finsetSum]
  · refine sum_image' _ fun x _ ↦ ?_
    rw [integral_const_mul,slice_int,mul_sum]
    exact sum_congr rfl fun y hy ↦ by rw [(mem_filter.mp hy).2]
  exact fun p _ ↦ torus_integrable (continuous_const.mul ((slice_continuous s f i p).norm.pow 2))

theorem replace_integral (i : Fin N) {G : Torus N → ℝ} (hc : Continuous G) :
    (∫ X, ∫ r, G (replace X i r)) = ∫ X, G X := by
  have he (X : Torus N) : (∫ r, G (replace X i r)) =
      ∫ r, G (X + place i r) := integral_sub_right_eq_self (fun r ↦ G (X + place i r)) _
  have hi : Continuous (Function.uncurry (fun (X : Torus N) (r : Site) ↦ G (X + place i r))) :=
    hc.comp (continuous_fst.add ((continuous_place i).comp continuous_snd))
  simp_rw [he]
  rw [integral_integral_swap_of_hasCompactSupport hi (HasCompactSupport.of_compactSpace _)]
  simp only [integral_add_right_eq_self]
  simp

end CoulombBEC
