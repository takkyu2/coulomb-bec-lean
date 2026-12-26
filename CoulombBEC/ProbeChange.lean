module

public import CoulombBEC.TwoTimes
public import CoulombBEC.FieldTwist

/-!
# One prescribed signed linear combination of field increments
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Q : Type} [Fintype Q] [Nonempty Q] {b : Box} {τ A L E C : ℝ}
    {F : FieldFn b.N} {U V : Torus b.N → ℝ} {z : Q → Site} {v : Q → Space} {c : Q → ℝ}

theorem PathGrid.avg_scale (j : PathGrid b τ) (E c : ℝ) (G : j.Path → ℝ) :
    j.average E (fun y ↦ c * G y) = c * j.average E G := by
  unfold average
  rw [mul_expect]
  exact expect_congr rfl fun _ _ ↦ by ring

theorem PathGrid.avg_add (j : PathGrid b τ) (E : ℝ) (G H : j.Path → ℝ) :
    j.average E (fun y ↦ G y + H y) = j.average E G + j.average E H := by
  simp only [average,mul_add,expect_add_distrib]

theorem PathGrid.avg_sum {I : Type} [Fintype I] (j : PathGrid b τ) (E : ℝ)
    (G : I → j.Path → ℝ) :
    j.average E (fun y ↦ ∑ i, G i y) = ∑ i, j.average E (G i) := by
  simp only [average,mul_sum]
  rw [CoulombBEC.avg_sum]

def probePrice (p : Pricing) (L A : ℝ) := 4*A + |driftPrice p L A| + 2

theorem Bottom.signed_change (h : Bottom b E) (p : Pricing) (hl : 40 < b.side/2)
    (hd : 1 ≤ b.density) (hz : ApartSites b.side z) (ha : AreaCount b.side L z)
    (hv : ∀ q, ‖v q‖ ≤ 1/8) (hc : ∀ q, |c q| ≤ A) (hτ : 0 < τ) (ht : τ ≤ 1) :
    ∀ᶠ j in refinements b τ E F, ∀ k : Fin (j.n+2), j.average E
      (fun y ↦ exp (driftTest b z v c (meshConfig (j.finish y)) -
        driftTest b z v c (meshConfig (y k)))) ≤ exp (probePrice p L A * Fintype.card Q) := by
  obtain ⟨U,hs,hu,hb⟩ := h.field_twist p hl hd hz ha hv hc
  filter_upwards [h.grid_switch (by linarith) hs hb hτ ht,grid_ready b τ E F] with j hh hj k
  let K := 4*A*(Fintype.card Q:ℝ)
  let V := fun y : j.Path ↦ exp (U (meshConfig (j.finish y)) - U (meshConfig (y k)))
  refine le_trans (b:=j.average E (fun y ↦ exp K * V y)) (hj.1.1.mono hτ ?_) ?_
  · intro y
    unfold V K
    rw [← exp_add,exp_le_exp]
    have h₁ := (abs_le.mp (hu (meshConfig (j.finish y)))).1
    have h₂ := (abs_le.mp (hu (meshConfig (y k)))).2
    linarith only [h₁,h₂]
  rw [PathGrid.avg_scale]
  refine (mul_le_mul_of_nonneg_left (hh k) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card Q)),
    abs_of_pos b.density_pos]
  have hn : 1 ≤ (Fintype.card Q:ℝ) := by exact_mod_cast Fintype.card_pos (α:=Q)
  unfold probePrice K
  linarith only [hn,div_le_self (show 0 ≤ |driftPrice p L A| * Fintype.card Q by positivity) hd]

end CoulombBEC
