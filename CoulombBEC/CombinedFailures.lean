module

public import CoulombBEC.PathAlternatives

/-!
# Joining two tests uniformly over the subfamilies of a finite set
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {E τ d c c' : ℝ} {Q : Type} [Fintype Q] {F : FieldFn b.N}

def JointFailure (b : Box) {τ : ℝ} (E c d : ℝ) (j : PathGrid b τ)
    (U : Q → j.Path → Prop) :=
  ∀ s : Finset Q, s.Nonempty → j.chance E (fun x ↦ ∀ q ∈ s, U q x) ≤ exp (-(c*d*s.card))

theorem joint_failure {U : (j : PathGrid b τ) → Q → j.Path → Prop}
    (hu : ∀ s : Finset Q, s.Nonempty →
      ∀ᶠ j in refinements b τ E F, j.chance E (fun x ↦ ∀ q : s, U j q x)
        ≤ exp (-(c*d*Fintype.card s))) :
    ∀ᶠ j in refinements b τ E F, JointFailure b E c d j (U j) := by
  classical
  apply eventually_all.mpr
  intro s
  by_cases hs : s.Nonempty
  · filter_upwards [hu s hs] with j hj _
    simpa only [Subtype.forall,Fintype.card_coe] using hj
  exact Eventually.of_forall fun _ h ↦ (hs h).elim

theorem joint_pair [Nonempty Q] {U V : (j : PathGrid b τ) → Q → j.Path → Prop}
    (hτ : 0 < τ) (hc : 0 < c) (hc' : 0 < c') (hd : witnessScale 2 (min c c') ≤ d)
    (hu : ∀ᶠ j in refinements b τ E F, JointFailure b E c d j (U j))
    (hv : ∀ᶠ j in refinements b τ E F, JointFailure b E c' d j (V j)) :
    ∀ᶠ j in refinements b τ E F,
      j.chance E (fun x ↦ ∀ q, U j q x ∨ V j q x) ≤
        exp (-(witnessRate 2 (min c c') * d * Fintype.card Q)) := by
  have hp := lt_min hc hc'
  have hd' := (witnessScale_pos (by norm_num : 0 < 2) hp).trans_le hd
  filter_upwards [hu,hv,grid_ready b τ E F] with j hj hk h
  let W : Q → Bool → j.Path → Prop := fun q a ↦ if a then U j q else V j q
  refine h.1.1.rare hτ hp (d:=d) (by simpa using hd) W _ ?_ ?_
  · intro x hx q
    rcases hx q with hq|hq
    · exact ⟨true,hq⟩
    · exact ⟨false,hq⟩
  intro i s hs
  cases i
  · refine (hk s hs).trans (exp_le_exp.mpr (neg_le_neg ?_))
    gcongr
    exact min_le_right ..
  · refine (hj s hs).trans (exp_le_exp.mpr (neg_le_neg ?_))
    gcongr
    exact min_le_left ..

end CoulombBEC
