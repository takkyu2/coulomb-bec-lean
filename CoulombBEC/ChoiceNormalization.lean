module

public import CoulombBEC.RouteChoices

/-!
# Exact normalization at fixed tracks for a sampled label in each internal cell
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ e D M : ℝ} {j : PathGrid b τ} {m : ℕ} {x : j.Tracks}
    {R : Seats (Fin b.N) m} {W : j.Tracks → ℝ}

def supply (j : PathGrid b τ) (I : Finset (Fin b.N)) (x : j.Tracks) :=
  ∑ i ∈ I, j.retained (x i)

def payment (j : PathGrid b τ) (R : Seats (Fin b.N) m) (W : j.Tracks → ℝ)
    (x : j.Tracks) := W x * ∏ i, (j.supply (R.pool i) x)⁻¹

theorem supply_eq (j : PathGrid b τ) (I : Finset (Fin b.N)) (x : j.Tracks) :
    j.supply I x = ∑ i : ↥I, j.retained (x i) := (sum_attach I _).symm

theorem supply_nn (j : PathGrid b τ) (I : Finset (Fin b.N)) (x : j.Tracks) :
    0 ≤ j.supply I x := sum_nonneg (fun _ _ ↦ flag_nn _)

theorem payment_nn (R : Seats (Fin b.N) m) (hw : ∀ x, 0 ≤ W x) (x : j.Tracks) :
    0 ≤ j.payment R W x := mul_nonneg (hw x) (prod_nonneg fun _ _ ↦
      inv_nonneg.mpr (j.supply_nn ..))

theorem supply_product (j : PathGrid b τ) (R : Seats (Fin b.N) m) (x : j.Tracks) :
    (∑ r : R.Pick, ∏ k, j.retained (x (R.take r k))) =
      ∏ k, j.supply (R.pool k) x := by
  simp_rw [supply_eq]
  exact (Fintype.prod_sum (fun k (a : ↥(R.pool k)) ↦ j.retained (x a))).symm

variable [NeZero m]

theorem paid_sum (h : W x ≠ 0 → ∀ i, 0 < j.supply (R.pool i) x) :
    (∑ r : R.Pick, j.restricted (R.relay r) (j.payment R W) x) =
      W x * j.retained (x R.tag) := by
  simp only [restricted,R.prod_labels,← mul_sum,supply_product,payment,prod_inv_distrib]
  by_cases hh : W x = 0
  · rw [hh,zero_mul,zero_mul,zero_mul]
  have hn := (prod_pos (s:=univ) (fun i _ ↦ h hh i)).ne'
  field_simp

theorem flux_sum {ι : Type} [Fintype ι] (j : PathGrid b τ) (e : ℝ) (Y : j.Point)
    (G : ι → j.Tracks → ℝ) :
    j.flux e Y (fun x ↦ ∑ i, G i x) = ∑ i, j.flux e Y (G i) := by
  simp only [flux,mul_sum]
  exact CoulombBEC.avg_sum _

def dispatch (j : PathGrid b τ) (e : ℝ) (Y : j.Point) (R : Seats (Fin b.N) m)
    (a : j.Vertex) (hD : 1 ≤ D) (W : j.Tracks → ℝ) (x : j.Tracks) :=
  ∑ r : R.Pick, j.pulse e Y (R.relay r) a hD (j.payment R W) x

theorem Fine.dispatch_id (hj : j.Fine M) (hu : GridEndpoint j.u) (hl : 1 ≤ b.side)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hs : τ ≤ tubeTime)
    {Y : j.Point} {a : j.Vertex} (hD : 1 ≤ D)
    (hp : ∀ r : R.Pick, j.adjacent Y (R.relay r) a D) (e : ℝ)
    (hw : ∀ x, W x ≠ 0 → ∀ i, 0 < j.supply (R.pool i) x) :
    j.flux e Y (j.dispatch e Y R a hD W) =
      j.flux e (Function.update Y R.tag a) (fun x ↦ W x * j.retained (x R.tag)) := by
  unfold dispatch
  rw [flux_sum]
  simp_rw [show ∀ r : R.Pick, j.flux e Y (j.pulse e Y (R.relay r) a hD (j.payment R W)) =
    j.flux e (Function.update Y (R.relay r).tag a)
      (j.restricted (R.relay r) (j.payment R W)) from
        fun r ↦ hj.flux_pulse hu hl hτ ht hs hD (hp r) e _]
  change (∑ r : R.Pick, j.flux e (Function.update Y R.tag a)
    (j.restricted (R.relay r) (j.payment R W))) = _
  rw [← flux_sum]
  congr 1
  exact funext fun x ↦ paid_sum (hw x)

end PathGrid

end CoulombBEC
