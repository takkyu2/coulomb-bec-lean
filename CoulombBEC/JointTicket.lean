module

public import CoulombBEC.CollisionDiscount

/-!
# Summing the inverse choices with an inverse-density gain for every internal coincidence
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ v K : ℝ} {j : PathGrid b τ} {m : ℕ} [NeZero m]
    {R T : Seats (Fin b.N) m}

def pairTicket (j : PathGrid b τ) (v : ℝ) (R T : Seats (Fin b.N) m)
    (a : Fin b.N) (H : Finset (Fin m)) (x : j.Tracks) (r : R.Pick) (s : T.Pick) :=
  j.ticket v R (R.mandatory T) (Seats.enlarged H) (fun _ ↦ a) x r *
    j.ticket v T H ∅ (R.take r) x s

theorem pairTicket_nn (hv : 0 ≤ v) (a : Fin b.N) (H : Finset (Fin m)) (x : j.Tracks)
    (r : R.Pick) (s : T.Pick) : 0 ≤ j.pairTicket v R T a H x r s :=
  mul_nonneg (ticket_nn _ _ _ _ hv ..) (ticket_nn _ _ _ _ hv ..)

theorem pairTicket_sum (hv : 0 ≤ v) (hk : 1 ≤ K)
    (hr : ∀ i, (R.pool i).card * v ≤ K) (ht : ∀ i, (T.pool i).card * v ≤ K)
    (a : Fin b.N) (H : Finset (Fin m)) (x : j.Tracks) :
    (∑ r, ∑ s, j.pairTicket v R T a H x r s) ≤
      v^(R.mandatory T).card * (K^2*v)^H.card := by
  let G := j.ticket v R (R.mandatory T) (Seats.enlarged H) (fun _ ↦ a) x
  have hb (r : R.Pick) : (∑ s, j.pairTicket v R T a H x r s) ≤ G r * v^H.card := by
    simp only [pairTicket,← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (ticket_nn _ _ _ _ hv ..)
    simpa using (ticket_sum T H ∅ (R.take r) hv hk ht x)
  have ha := sum_le_sum (s:=univ) (fun i _ ↦ hb i)
  rw [← sum_mul] at ha
  refine (ha.trans (mul_le_mul_of_nonneg_right (ticket_sum R (R.mandatory T) (Seats.enlarged H)
    (fun _ ↦ a) hv hk hr x) (pow_nonneg hv _))).trans ?_
  rw [mul_assoc,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hk (Seats.enlarged_card H)) (pow_nonneg hv _)) (pow_nonneg hv _)

end PathGrid

namespace PathGrid

variable {b : Box} {τ v : ℝ} {j : PathGrid b τ} {m : ℕ} [NeZero m]
    {R T : Seats (Fin b.N) m} {r : R.Pick} {s : T.Pick} {S : Finset (Fin b.N)}
    {E F : Finset (Fin m)} {P : j.Pairing} {y z u : j.Tracks} {W V : j.Tracks → ℝ}

structure ChoiceWeight (j : PathGrid b τ) (v : ℝ) (R : Seats (Fin b.N) m)
    (W : j.Tracks → ℝ) : Prop where
  nn : ∀ y, 0 ≤ W y
  cap : ∀ y, W y ≤ 1
  funded : ∀ y, W y ≠ 0 → ∀ i, 1 ≤ v * j.supply (R.pool i) y

theorem Pairing.Selected.joint (h : P.Selected R T r s) (hx : P.Spliced S y z u)
    (hv : 0 < v) (hr : CloseRows R T r s S E) (ht : CloseRows T R s r S F)
    (hW : j.ChoiceWeight v R W) (hV : j.ChoiceWeight v T V) (hy : W y ≠ 0) (hz : V z ≠ 0) :
    j.payment R W y * j.payment T V z ≤
      (1+2*v)^(E.card+F.card) * j.tagFactor R T (R.hits T r s) u *
        j.pairTicket v R T (P.one.other P.two) (R.hits T r s) u r s := by
  have h₁ := (h.left hx hr (hW.funded y hy)).bound hv (hW.cap y)
  have h₂ := (h.right hx ht (hV.funded z hz)).bound hv (hV.cap z)
  rw [h.tags hx,mul_one,pow_add,pairTicket,mul_mul_mul_comm]
  exact mul_le_mul h₁ h₂ (payment_nn T hV.nn z) ((payment_nn R hW.nn y).trans h₁)

end PathGrid

end CoulombBEC
