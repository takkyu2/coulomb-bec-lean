module

public import CoulombBEC.PartnerLabels

/-!
# Two-transmission bound at fixed terminal data; the picks have disappeared from the charges
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Crossing

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {n m : ℕ} [NeZero n] [NeZero m]
  {g : Gate} {Y : j.Point} {l : Fin b.N → ℕ} {x y : j.Tracks}
  (C D : j.Crossing g Y n m) (d f : Detour n m)

variable {e : ℝ}

def dual (a : Fin b.N) (u : j.Tracks) :=
  j.jointOutput (g.inverse b) g.selectionCap (C.seats d) (D.seats f) (C.nearSet D d f)
    (C.multiplier D d f a) u

theorem dual_nn (a : Fin b.N) (u : j.Tracks) : 0 ≤ C.dual D d f a u := by
  have hv := g.inverse_pos b
  unfold dual jointOutput
  exact sum_nonneg fun _ _ ↦ mul_nonneg
    (mul_nonneg (C.multiplier_nn D d f a _ u) (tagFactor_nn ..)) (by positivity)

theorem dual_bound (he : j.Valid e) (hτ : 0 < τ) (hl : 1 < b.side/2)
    (hj : j.Prepared g.t g.tube g.tube (movementPrice g.tube g.pairLevel)) :
    j.flux e Y (fun x ↦ C.output e d x * D.output e f x) ≤
      ∑ a ∈ C.partners D, j.flux e (j.secondEnd Y C.tag a C.dest D.dest) (C.dual D d f a) := by
  have hn : 0 ≤ ∑ a ∈ C.partners D,
      j.flux e (j.secondEnd Y C.tag a C.dest D.dest) (C.dual D d f a) :=
    sum_nonneg fun _ _ ↦ flux_nn he hτ _ (C.dual_nn D d f _)
  by_cases ha : ∃ x, C.lane.chosen g j Y d x
  swap
  · simpa [C.output_zero ha,flux,expect_eq_sum_div_card] using hn
  by_cases hb : ∃ y, D.lane.chosen g j Y f y
  swap
  · simpa [D.output_zero hb,flux,expect_eq_sum_div_card] using hn
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine dispatch_pair (B:=C.multiplier D d f) (C:=C.nearSet D d f)
    (R:=C.seats d) (T:=D.seats f) (A:=C.partners D)
    (W:=C.lane.gain g j Y d) (V:=D.lane.gain g j Y f)
    he hτ (g.inverse_pos b).le g.selectionCap_ge (C.ticket d hx) (D.ticket f hy)
    (fun _ _ _ _ ↦ C.multiplier_nn D d f _ _) g.tube_large ?_
  intro r s
  obtain ⟨l,h,k⟩ := (C.aligned D d f).ranked r s
  let X := C.duo D d f h k
  let H := (C.seats d).hits (D.seats f) r s
  refine ⟨X.one.other X.two,C.partner D d f r s,H,C.hits D d f r s,?_⟩
  refine (C.selected D d f h k).reverse_bound
    ((C.routed D d f h k).contacts (zero_lt_one.trans_le g.tube_large)) (g.inverse_pos b)
    he hj (C.steps D d f h k) (C.local_pair D d f h k) (C.regulated D d f h k hx hy)
    (C.weight d) (D.weight f) (C.close_left D d f h k) (C.close_right D d f h k)
    (C.multiplier_nn D d f _ _) ?_
  intro y z u hu hy hz
  have hp : C.Possible D d f u :=
    ⟨r,s,l,h,k,y,z,hu,of_not_not fun e ↦ hy (flag_no e),of_not_not fun e ↦ hz (flag_no e)⟩
  rw [multiplier,flag,ite_eq_left hp,one_mul]
  exact C.fee_bound D d f h k hτ hl u

end PathGrid.Crossing

end CoulombBEC
