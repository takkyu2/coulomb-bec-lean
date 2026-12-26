module

public import CoulombBEC.JointTicket

/-!
# Two sampled permutations compared at their actual reverse destination
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ e v K L : ℝ} {j : PathGrid b τ} {m : ℕ} [NeZero m]
    {R T : Seats (Fin b.N) m} {r : R.Pick} {s : T.Pick} {S : Finset (Fin b.N)}
    {E F : Finset (Fin m)} {P : j.Pairing} {W V B : j.Tracks → ℝ}
    {t : Finset Space}

def secondEnd (j : PathGrid b τ) (Y : j.Point) (i k : Fin b.N) (a c : j.Vertex) :=
  Function.update (Function.update Y i a) k c

def reverseWeight (j : PathGrid b τ) (v : ℝ) (R T : Seats (Fin b.N) m) (r : R.Pick)
    (s : T.Pick) (k : Fin b.N) (H : Finset (Fin m)) (B : j.Tracks → ℝ) (x : j.Tracks) :=
  B x * j.tagFactor R T H x * j.pairTicket v R T k H x r s

theorem reverseWeight_nn (hv : 0 ≤ v) (hb : ∀ x, 0 ≤ B x) (r : R.Pick) (s : T.Pick)
    (k : Fin b.N) (H : Finset (Fin m)) (x : j.Tracks) :
    0 ≤ j.reverseWeight v R T r s k H B x :=
  mul_nonneg (mul_nonneg (hb _) (tagFactor_nn ..)) (pairTicket_nn hv ..)

theorem Pairing.Selected.reverse_bound (h : P.Selected R T r s)
    (hc : P.Contacts S K) (hv : 0 < v) (he : j.Valid e)
    (hj : j.Prepared t P.wide K (movementPrice P.wide L))
    (hp : P.Steps) (hl : P.Local K) (hm : P.Regulated t L)
    (hW : j.ChoiceWeight v R W) (hV : j.ChoiceWeight v T V)
    (hr : CloseRows R T r s S E) (ht : CloseRows T R s r S F)
    (hb : ∀ u, 0 ≤ B u)
    (hw : ∀ y z u, P.Spliced S y z u → W y ≠ 0 → V z ≠ 0 →
      exp (P.cost hc.subset t K L u) * (1+2*v)^(E.card+F.card) ≤ B u) :
    j.flux e P.base (fun x ↦
      j.pulse e P.base (R.relay r) P.a P.large (j.payment R W) x *
      j.pulse e P.base (T.relay s) P.c P.large (j.payment T V) x) ≤
      j.flux e (j.secondEnd P.base R.tag (P.one.other P.two) P.a P.c)
        (j.reverseWeight v R T r s (P.one.other P.two) (R.hits T r s) B) := by
  have hh : P.one.tag = R.tag := by rw [h.one]; rfl
  rw [← h.one,← h.two,← hh]
  refine hc.flux_pair he hj hp hl hm (reverseWeight_nn hv.le hb r s _ _) ?_
  intro y z u hu hy hz
  have h₁ := left_ne_zero_of_mul hy
  have h₂ := left_ne_zero_of_mul hz
  have hx := h.joint hu hv hr ht hW hV h₁ h₂
  refine (mul_le_mul_of_nonneg_left hx (exp_pos (P.cost hc.subset t K L u)).le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hw y z u hu h₁ h₂) (tagFactor_nn ..))
    (pairTicket_nn hv.le ..)

theorem reverseWeight_sum (hv : 0 ≤ v) (hk : 1 ≤ K) (hb : ∀ x, 0 ≤ B x)
    (hr : ∀ i, (R.pool i).card * v ≤ K) (ht : ∀ i, (T.pool i).card * v ≤ K)
    (a : Fin b.N) (H : Finset (Fin m)) (x : j.Tracks) :
    (∑ r, ∑ s, j.reverseWeight v R T r s a H B x) ≤
      B x * j.tagFactor R T H x * (v^(R.mandatory T).card * (K^2*v)^H.card) := by
  simp only [reverseWeight,← mul_sum]
  exact mul_le_mul_of_nonneg_left (pairTicket_sum hv hk hr ht a H x)
    (mul_nonneg (hb x) (tagFactor_nn ..))

end PathGrid

end CoulombBEC
