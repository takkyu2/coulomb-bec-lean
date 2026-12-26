module

public import CoulombBEC.Symmetries

/-!
# Exact zero total momentum and the absence of an elastic density line
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f : Amp N}

theorem total_kick (i : Fin N) (p : Wave) : totalMomentum (kick i p) = p := by
  rw [totalMomentum,sum_eq_single i]
  · simp
  · exact fun j _ h ↦ kick_other h _
  · simp

theorem total_sub (x y : Config N) :
    totalMomentum (x-y) = totalMomentum x - totalMomentum y :=
  sum_sub_distrib x y

theorem total_transfer (x : Config N) (i j : Fin N) (p : Wave) :
    totalMomentum (x + transfer i j p) = totalMomentum x := by
  rw [show totalMomentum (x + _) = totalMomentum x + totalMomentum (transfer i j p) from
    sum_add_distrib, transfer,total_sub,total_kick,total_kick,sub_self,add_zero]

def reverseMoving (f : Amp N) : Amp N := fun x ↦ if totalMomentum x = 0 then f x else -f x

@[simp] theorem reverseMoving_sq (f : Amp N) (x : Config N) :
    reverseMoving f x ^ 2 = f x ^ 2 := by unfold reverseMoving; split <;> ring

theorem Domain.reverseMoving (h : Domain ℓ f) : Domain ℓ (CoulombBEC.reverseMoving f) := by
  simp only [Domain,reverseMoving_sq]
  exact h

theorem pairs_reverse (f : Amp N) (p : Wave) :
    pairs (reverseMoving f) (reverseMoving f) p = pairs f f p := by
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rfl
  refine tsum_congr fun x ↦ ?_
  simp only [reverseMoving,total_transfer]
  split <;> ring

theorem form_reverse (ℓ : ℝ) (f : Amp N) :
    form ℓ (reverseMoving f) = form ℓ f := by
  simp only [form,kinetic,reverseMoving_sq,interaction,pairs_reverse]

variable {b : Box} {ψ : Amp b.N}

theorem Ground.rest (h : Ground b ψ) (x : Config b.N) (hx : totalMomentum x ≠ 0) : ψ x = 0 := by
  have hm : Minimizes b (form b.side ψ) (reverseMoving ψ) :=
    ⟨h.1.reverseMoving,by rw [form_reverse,show mass (reverseMoving ψ) = mass ψ by simp [mass],h.2.2.1,mul_one]⟩
  have hy := congrFun (h.bottom.unique_at_zero hm h.minimizes
    (by simp [reverseMoving,totalMomentum])) x
  simp only [reverseMoving, ite_eq_right hx] at hy
  linarith

theorem Ground.density_support (h : Ground b ψ) (p : Wave) (x : Config b.N)
    (hx : totalMomentum x ≠ p) : densityMode p ψ x = 0 := by
  refine sum_eq_zero fun i _ ↦ h.rest _ ?_
  rw [total_sub,total_kick]
  exact sub_ne_zero.mpr hx

theorem Ground.no_elastic (h : Ground b ψ) {p : Wave} (hp : p ≠ 0) :
    dot ψ (densityMode p ψ) = 0 := by
  rw [dot_eq]
  have hh (x : Config b.N) : ψ x * densityMode p ψ x = 0 := by
    by_cases hx : totalMomentum x = 0
    · rw [h.density_support p x (by rw [hx]; exact hp.symm),mul_zero]
    rw [h.rest x hx,zero_mul]
  simp [hh]

end CoulombBEC
