module

public import CoulombBEC.RecordMass

/-!
# Envelope for the two costs at a fixed geometric code
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Corridor

variable {b : Box} {n m : ℕ} [NeZero n] {g : Gate} {τ : ℝ}
    {j : PathGrid b τ} {Y : j.Point} {x : j.Tracks} {p : j.Path}
    {d f : Detour n m} {r : Rides n m} {U : Finset (Roof.Node n)}
    (C : Corridor g b n m)

open Roof

def basic (U : Finset (Node n)) (z : Pair.Code U) (p : j.Path) :=
  C.scale U + flag (1 ≤ C.scale U) * C.fixed U z (j.loadAt g p) (C.zone U)

def bulkFee (U : Finset (Node n)) (z : Pair.Code U) (p : j.Path) :=
  g.costRate / b.density * C.basic U z p

def heavyFee [NeZero m] (U : Finset (Node n)) (z : Pair.Code U)
    (H : Finset (Fin m)) (p : j.Path) :=
  10 * C.fixed U z (j.loadAt g p) (insert (Seats.finalSlot m) (Seats.enlarged H))

theorem basic_nn (hτ : 0 < τ) (U : Finset (Node n)) (z : Pair.Code U) (p : j.Path) :
    0 ≤ C.basic U z p :=
  add_nonneg (C.scale_nn U) (mul_nonneg (flag_nn _) (C.fixed_nn U z
    (fun v ↦ (PathGrid.loadAt_pos hτ _ _ v).le) _))

theorem bulkFee_nn (hτ : 0 < τ) (U : Finset (Node n)) (z : Pair.Code U) (p : j.Path) :
    0 ≤ C.bulkFee U z p :=
  mul_nonneg (div_pos g.costRate_pos b.density_pos).le (C.basic_nn hτ U z p)

theorem heavyFee_nn [NeZero m] (hτ : 0 < τ) (U : Finset (Node n)) (z : Pair.Code U)
    (H : Finset (Fin m)) (p : j.Path) : 0 ≤ C.heavyFee U z H p :=
  mul_nonneg (by norm_num) (C.fixed_nn U z (fun v ↦ (PathGrid.loadAt_pos hτ _ _ v).le) _)

variable {C}

theorem Recorded.local_cost (h : C.Recorded p U) (hr : C.Below r p) (hτ : 0 < τ)
    (hu : ∀ x ∈ U, 0 < x.2) :
    let F := j.loadAt g p
    let z := (encoder n m).sign U r
    PathGrid.Pairing.relayConstant g.tube g.tube / b.density *
      (C.cost r + flag (1 ≤ (1+g.fringe)^2*C.cost r)*(10*C.tally r F (C.band r))) +
      4*g.inverse b * (C.band r).card ≤ C.bulkFee U z p := by
  intro F z
  have hn (v) : 0 ≤ F v := (PathGrid.loadAt_pos hτ _ _ v).le
  have ha : flag (1 ≤ (1+g.fringe)^2*C.cost r) * C.tally r F (C.band r) ≤
      flag (1 ≤ C.scale U) * C.fixed U z F (C.zone U) :=
    mul_le_mul (flag_mono fun hh ↦ hh.trans (h.scaled hr hu))
      (((h.printed hr).tally hn).trans (C.fixed_mono U z hn (h.band hr)))
      (Curve.both_nn _ _ hn _) (flag_nn _)
  have hb : C.cost r + flag (1 ≤ (1+g.fringe)^2*C.cost r)*(10*C.tally r F (C.band r)) ≤
      10*C.basic U z p := by
    change _ ≤ 10*(C.scale U + flag (1 ≤ C.scale U) * C.fixed U z F (C.zone U))
    linarith only [ha,h.price hr hu,C.scale_nn U]
  have hc : ((C.band r).card : ℝ) ≤ C.basic U z p :=
    le_add_of_le_of_nonneg (h.band_size hr hu) (mul_nonneg (flag_nn _) (C.fixed_nn U z hn _))
  have hd := PathGrid.Pairing.relayConstant_pos g.tube_large g.tube_large
  have hp := mul_le_mul_of_nonneg_left hb (div_pos hd b.density_pos).le
  have hq := mul_le_mul_of_nonneg_left hc (mul_pos (by norm_num : (0:ℝ)<4)
    (div_pos g.inverseRate_pos b.density_pos)).le
  rw [Gate.inverse_eq,bulkFee,Gate.costRate,add_div,mul_div_assoc,mul_div_assoc]
  linarith only [hp,hq]

end Corridor

end CoulombBEC
