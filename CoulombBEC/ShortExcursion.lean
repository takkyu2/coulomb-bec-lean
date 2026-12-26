module

public import CoulombBEC.DyadicInterval

/-!
# Uniform control at every time by chaining dyadic intervals
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {T D : ℕ} {h : T = 2^D} {ℓ : ℝ} {x : Fin (T+1) → Site}

theorem ShortTrip.left (hx : ShortTrip ℓ h x) (hl : 0 < ℓ)
    (j a : ℕ) (hj : j ≤ D) (ha : a < 2^j) (i : Fin (T+1))
    (hi : i.val = a*2^(D-j)) :
    siteRadius ℓ (x i - x 0) ≤ 3/32 * (1-(3/4:ℝ)^j) := by
  induction j generalizing a i with
  | zero =>
    have h₀ : a = 0 := by simp only [pow_zero] at ha; omega
    have he : i = 0 := Fin.ext (by simp [hi,h₀])
    simp [he]
  | succ j ih =>
    rw [pow_succ] at ha
    have hk : a/2 < 2^j := by omega
    have hb : a/2*2 < 2^(j+1) := by rw [pow_succ]; omega
    let e : ClockBlock D := ⟨⟨j+1,by omega⟩,⟨a/2*2,hb⟩⟩
    have he : (e.time h).l.val = a/2 * 2^(D-j) := by
      change a/2*2 * 2^(D-(j+1)) = _
      rw [show D-j = D-(j+1)+1 by omega,pow_succ]
      ring
    have hp := ih _ (by omega) hk _ he
    have hu : siteRadius ℓ (x i - x (e.time h).l) ≤ clockScale (j+1) := by
      rcases Nat.mod_two_eq_zero_or_one a with hr | hr
      · have hei : i = (e.time h).l := Fin.ext (by
          change i.val = a/2*2 * 2^(D-(j+1))
          rw [hi,show a/2*2 = a by omega])
        rw [hei,sub_self,siteRadius_zero]
        unfold clockScale; positivity
      · have hei : i = (e.time h).r := Fin.ext (by
          change i.val = (a/2*2+1) * 2^(D-(j+1))
          rw [hi,show a/2*2+1 = a by omega])
        rw [hei]
        exact (hx e).trans (tripScale_bounds _).2
    have ht := siteRadius_sub hl (x i) (x 0) (x (e.time h).l)
    rw [← siteRadius_neg ℓ (x 0 - _),neg_sub] at ht
    unfold clockScale at hu
    rw [pow_succ] at hu ⊢
    linarith only [ht,hp,hu]

theorem ShortTrip.stays (hx : ShortTrip ℓ h x) (hl : 0 < ℓ) (i : Fin (T+1)) :
    siteRadius ℓ (x i - x (Fin.last T)) ≤ 1/8 := by
  induction i using Fin.lastCases with
  | last => rw [sub_self,siteRadius_zero]; norm_num
  | cast i =>
    have hp := hx.left hl D i.val le_rfl (by omega) i.castSucc (by simp)
    refine (siteRadius_sub hl _ _ (x 0)).trans ?_
    linarith only [hp,hx.ends,show 0 ≤ (3/4:ℝ)^D by positivity]

end CoulombBEC
