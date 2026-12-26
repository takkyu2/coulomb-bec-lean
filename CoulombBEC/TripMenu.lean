module

public import CoulombBEC.TraceCost
public import CoulombBEC.CensusTransport
public import CoulombBEC.TripEntropy

/-!
# Positive decomposition of the exponential count of long tracks
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {D T N : ℕ} {ℓ L B : ℝ}

def menuTilt (ℓ : ℝ) (h : T = 2^D) (L : ℝ) :
    Option (TripWitness D) → Fin T → Site → ℝ
  | none => fun _ _ ↦ 0
  | some w => tripTest ℓ h L w

def menuCharge (h : T = 2^D) (L : ℝ) : Option (TripWitness D) → Fin T → ℝ
  | none => fun _ ↦ 0
  | some w => tripCharge h L w.1

def menuPrice : Option (TripWitness D) → ℝ
  | none => 0
  | some _ => 1

def menuFactor (B L : ℝ) (g : Site → ℝ) : Option (TripWitness D) → Site → ℝ
  | none => fun _ ↦ 1
  | some w => fun x ↦ √(exp B * exp (-tripFee L w)) * √(g x)

def farMark (ℓ : ℝ) (h : T = 2^D) (g : Site → ℝ) (x : Fin (T+1) → Site) :=
  open Classical in if ShortTrip ℓ h x then 0 else g (x (Fin.last T))

theorem farMark_nn {h : T = 2^D} {g : Site → ℝ} (hg : ∀ x, 0 ≤ g x)
    (x : Fin (T+1) → Site) : 0 ≤ farMark ℓ h g x := by
  unfold farMark
  split
  · exact le_rfl
  · exact hg _

theorem menu_label (hl : 0 < ℓ) (h : T = 2^D) (w : Option (TripWitness D))
    (t : Fin T) (i : Fin N) :
    LabelTest ℓ i (fun X ↦ menuTilt ℓ h L w t (site X i)) (menuCharge h L w t) := by
  cases w with
  | none => exact LabelTest.zero _ _
  | some w => exact tripTest_label hl h i w t

theorem menuTerm (h : T = 2^D) (g : Site → ℝ) (w : TripWitness D)
    (x : Fin (T+1) → Site) :
    traceOption (menuTilt ℓ h L) (menuFactor B L g) (some w) x =
      exp B * (√(g (x 0)) * √(g (x (Fin.last T))) *
        exp (pathDiff (tripTest ℓ h L w) x - tripFee L w)) := by
  unfold traceOption
  rw [menuTilt,menuFactor,mul_mul_mul_comm,← sq,sq_sqrt (by positivity),sub_eq_add_neg,exp_add]
  ring

theorem menu_majorizes (hl : 0 < ℓ) (hL : 0 < L) (h : T = 2^D)
    {g : Site → ℝ} (hg : TransportWeight ℓ g) (hb : ∀ x, g x ≤ B)
    (x : Fin (T+1) → Site) :
    exp (farMark ℓ h g x) ≤ ∑ w, traceOption (menuTilt ℓ h L) (menuFactor B L g) w x := by
  rw [Fintype.sum_option]
  have h₁ : traceOption (menuTilt ℓ h L) (menuFactor B L g) none x = 1 := by
    simp [traceOption,menuTilt,menuFactor,pathDiff]
  rw [h₁]
  simp_rw [menuTerm]
  unfold farMark
  split
  · rw [exp_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ by positivity)
  next hx =>
    obtain ⟨w,hw⟩ := tripTest_detect hl hL hx
    refine (exp_linear (hg.1 _) (hb _)).trans (add_le_add le_rfl ?_)
    refine le_trans ?_ (single_le_sum (f := fun w : TripWitness D ↦
      exp B * (√(g (x 0)) * √(g (x (Fin.last T))) *
        exp (pathDiff (tripTest ℓ h L w) x - tripFee L w))) (fun _ _ ↦ by positivity)
      (mem_univ w))
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    refine (hg.2 (x 0) _).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_sub_iff_add_le.mpr hw)) (by positivity)

def farFactor (B L : ℝ) := exp 1 * exp B * 288 * exp (-L)

theorem farFactor_pos (B L : ℝ) : 0 < farFactor B L := by unfold farFactor; positivity

theorem menu_bound (hL : 3 ≤ L) {g : Site → ℝ} (hg : ∀ x, 0 ≤ g x) (B : ℝ) (x : Site) :
    (∑ w : Option (TripWitness D), exp (menuPrice w) * (menuFactor B L g w x)^2)
      ≤ exp (farFactor B L * g x) := by
  rw [Fintype.sum_option]
  simp only [menuPrice,menuFactor,exp_zero,one_pow,one_mul,mul_pow,
    sq_sqrt (show 0 ≤ g x from hg x),sq_sqrt (mul_nonneg (exp_pos _).le (exp_pos _).le)]
  refine le_trans ?_ (add_one_le_exp _)
  rw [add_comm]
  refine add_le_add ?_ le_rfl
  simp only [← mul_sum,← sum_mul]
  unfold farFactor
  have hh := mul_le_mul_of_nonneg_left (trip_penalty hL D)
    (show 0 ≤ exp 1 * exp B * g x from mul_nonneg (by positivity) (hg _))
  linarith only [hh]

end CoulombBEC
