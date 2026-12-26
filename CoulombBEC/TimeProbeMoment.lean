module

public import CoulombBEC.TimeProbe

/-!
# Joint moment for the signed field changes between two times
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Q : Type} [Fintype Q] [Nonempty Q] {b : Box} {τ A L E : ℝ}
    {F : FieldFn b.N} {z : Q → Site} {t : Finset Space}

def updatePrice (p : Pricing) (t : Finset Space) (L A : ℝ) :=
  Fintype.card (t × Bool) + probePrice p L (A*t.card)

def PathGrid.cloud (j : PathGrid b τ) (y : j.Path) (k : Fin (j.n+2)) : Torus b.N :=
  meshConfig (y k)

def PathGrid.changes (j : PathGrid b τ) (t : Finset Space) (x : Site)
    (k : Fin (j.n+2)) (y : j.Path) :=
  probeChange b t x (meshConfig (j.finish y)) (j.cloud y k)

open Classical in
theorem choice_entropy {α : Type} [Fintype α] (c : ℝ) (Q : Type) [Fintype Q] :
    (∑ _ : Q → α, exp (c * Fintype.card Q)) ≤
      exp ((Fintype.card α + c)*Fintype.card Q) := by
  classical
  rw [sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow,add_mul,exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [mul_comm,exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by linarith only [add_one_le_exp (Fintype.card α)]) _

theorem Bottom.changes (h : Bottom b E) (p : Pricing) (hl : 40 < b.side/2)
    (hd : 1 ≤ b.density) (hz : ApartSites b.side z) (ha : AreaCount b.side L z)
    (hn : ProbeNet t) (hA : 0 ≤ A) (hτ : 0 < τ) (ht : τ ≤ 1) :
    ∀ᶠ j in refinements b τ E F, ∀ k : Fin (j.n+2), j.average E
      (fun y ↦ exp (A * ∑ q, j.changes t (z q) k y)) ≤
      exp (updatePrice p t L A * Fintype.card Q) := by
  classical
  have hu := eventually_all.mpr fun w : Q → t × Bool ↦
    h.signed_change (F:=F) p hl hd hz ha
      (fun q ↦ hn.size (w q).1 (w q).1.property) (fun q ↦ probeSign_size
        (show 0 ≤ A*t.card by positivity) (w q).2) hτ ht
  filter_upwards [hu,grid_ready b τ E F] with j hh hj k
  let H := fun (w : Q → t × Bool) (y : j.Path) ↦
    exp (choiceTilt b z A w (meshConfig (j.finish y)) - choiceTilt b z A w (j.cloud y k))
  refine le_trans (b:=j.average E (fun y ↦ ∑ w, H w y))
    (hj.1.1.mono hτ (fun y ↦ choice_change hn hA z _ _)) ?_
  rw [j.avg_sum]
  exact (sum_le_sum fun w _ ↦ hh w k).trans (choice_entropy (α:=t × Bool) _ _)

end CoulombBEC
