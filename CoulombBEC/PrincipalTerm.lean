module

public import CoulombBEC.RecordResidue

/-!
# The sole term that is not integrated as an error is the pair of retained tags
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ : ℝ}

def leading (j : PathGrid b τ) (i k : Fin b.N) (x : j.Tracks) :=
  flag (i ≠ k) * (j.retained (x i) * j.retained (x k))

theorem leading_nn (j : PathGrid b τ) (i k : Fin b.N) (x : j.Tracks) :
    0 ≤ j.leading i k x := mul_nonneg (flag_nn _) (mul_nonneg (flag_nn _) (flag_nn _))

end PathGrid

namespace PathGrid.Crossing

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {n m : ℕ} [NeZero n] [NeZero m]
  {g : Gate} {Y : j.Point} {l : Fin b.N → ℕ} {x y : j.Tracks}
  (C D : j.Crossing g Y n m) (d f : Detour n m)

open Roof Corridor

variable {p : j.Path} {U : Finset (Roof.Node n)} {u : j.Tracks}

def extra := if C.tag = D.tag then g.inverse b else 1

omit [NeZero m] in
theorem extra_pos : 0 < C.extra D := by
  rw [extra]
  split
  · exact g.inverse_pos b
  exact zero_lt_one

theorem mandatory : g.inverse b ^ ((C.seats d).mandatory (D.seats f)).card = C.extra D := by
  rw [Seats.mandatory,extra]
  change g.inverse b ^ (if C.tag = D.tag then {Seats.finalSlot m} else (∅ : Finset (Fin m))).card = _
  split <;> simp

theorem heavy (hτ : 0 < τ) (hu : (C.corridor D).Recorded p U)
    (hr : (C.corridor D).Below (d,f) p) {H : Finset (Fin m)}
    (hh : H ⊆ C.nearSet D d f) :
    C.impact D d f p H ≤
      (C.corridor D).heavyFee U ((encoder n m).sign U (d,f)) H p := by
  rw [impact]
  split
  · exact Corridor.heavyFee_nn _ hτ _ _ _ _
  exact mul_le_mul_of_nonneg_left ((hu.affected hr hh).tally
    (fun z ↦ (loadAt_pos hτ _ p z).le)) (by norm_num)

omit [NeZero n] [NeZero m] in
private theorem exact_leading {a b s t : ℝ} (hx : a ≤ b) (hn : 0 ≤ t)
    (hs : t ≤ 1) (hg : s ≤ exp b) :
    exp a * t ≤ s*t + (exp b-s) := by
  linarith only [mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) hn,
    mul_le_of_le_one_right (sub_nonneg.mpr hg) hs]

omit [NeZero n] [NeZero m] in
private theorem bounded_leading {a b c d r s t : ℝ} (hh : a ≤ b) (hi : c ≤ d)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : t ≤ 1) :
    exp (a+c)*t*(r*s) ≤ r*(exp (b+d)*s) := by
  refine le_trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (exp_pos _).le ht).trans (exp_le_exp.mpr (add_le_add hh hi)))
    (mul_nonneg hr hs)) ?_
  exact le_of_eq (by ring)

omit [NeZero n] [NeZero m] in
private theorem two_cases {M : Prop} {a b c d r s t v x z w q : ℝ}
    (hx : a ≤ b) (hi : c ≤ d) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hq : 0 ≤ q) (hz : z = r)
    (he : M → c = 0 ∧ r = 1 ∧ s = 1 ∧ t = q ∧ v = 1 ∧ x = exp b-w)
    (hf : ¬M → x = exp (b+d)) :
    exp (a+c)*t*(z*s) ≤ v*(w*q) + r*(x*s) := by
  rw [hz]
  by_cases hm : M
  · obtain ⟨hc,hr,hs,htq,hv,hx'⟩ := he hm
    rw [hc,add_zero,hr,hs,hv,hx',one_mul,mul_one,one_mul,mul_one,one_mul,← htq]
    exact exact_leading hx ht ht' (hw'.trans (Real.one_le_exp_iff.mpr hb))
  rw [hf hm]
  exact le_add_of_nonneg_of_le (mul_nonneg hv (mul_nonneg hw hq))
    (bounded_leading hx hi hr hs ht')


theorem term (hτ : 0 < τ) (hu : (C.corridor D).Recorded p U)
    (hr : (C.corridor D).Below (d,f) p) (hv : ∀ v ∈ U, 0 < v.2)
    {H : Finset (Fin m)} (hh : H ⊆ C.nearSet D d f) (u : j.Tracks) :
    let z := (encoder n m).sign U (d,f)
    exp (C.fee D d f p H) * j.tagFactor (C.seats d) (D.seats f) H u *
      (g.inverse b^((C.seats d).mandatory (D.seats f)).card *
        (g.selectionCap^2*g.inverse b)^H.card) ≤
      flag (H = ∅) * (flag (U = ∅) * j.leading C.tag D.tag u) +
        C.extra D * ((C.corridor D).residue (C.tag = D.tag) U z H p *
          (g.selectionCap^2*g.inverse b)^H.card) := by
  intro z
  let A := C.corridor D
  have hx : C.nearExpense D d f p ≤ A.bulkFee U z p := by
    simpa only [A,z,nearExpense,billed,nearSet,payment,route,Corridor.cost,Corridor.band,
      Corridor.tally,Corridor.left,Corridor.right,corridor] using hu.local_cost hr hτ hv
  have hw := g.inverse_pos b
  rw [fee]
  refine two_cases (M:=C.tag ≠ D.tag ∧ H = ∅) (x:=A.residue (C.tag = D.tag) U z H p)
    (v:=flag (H = ∅)) (w:=flag (U = ∅)) hx (C.heavy D d f hτ hu hr hh)
    (A.bulkFee_nn hτ U z p) (C.extra_pos D).le
    (s:=(g.selectionCap^2*g.inverse b)^H.card) (by positivity)
    (tagFactor_nn (C.seats d) (D.seats f) H u) (tagFactor_le ..)
    (flag_nn _) (flag_nn _) (flag_le _) (j.leading_nn C.tag D.tag u)
    (C.mandatory D d f) ?_ ?_
  · intro he
    refine ⟨by rw [impact,ite_eq_left he],by rw [extra,ite_eq_right he.1],
      ?_,?_,flag_yes he.2,by rw [residue,ite_eq_left he]⟩
    · rw [he.2,card_empty,pow_zero]
    rw [tagFactor,ite_eq_left (show (C.seats d).tag ≠ (D.seats f).tag ∧ H = ∅ from he),
      leading,flag_yes he.1,one_mul]
    rfl
  intro he
  rw [residue,ite_eq_right he]

end PathGrid.Crossing

end CoulombBEC
