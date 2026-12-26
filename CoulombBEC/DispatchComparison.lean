module

public import CoulombBEC.FluxSums

/-!
# Second moment after summing all the interior labels, with an exact leading coefficient
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ e v K D : ℝ} {j : PathGrid b τ} {m : ℕ} [NeZero m]
    {R T : Seats (Fin b.N) m} {W V : j.Tracks → ℝ}
    {Y : j.Point} {a c : j.Vertex} {A : Finset (Fin b.N)} {C : Finset (Fin m)}
    {B : Fin b.N → Finset (Fin m) → j.Tracks → ℝ}

def jointOutput (j : PathGrid b τ) (v K : ℝ) (R T : Seats (Fin b.N) m)
    (C : Finset (Fin m)) (B : Finset (Fin m) → j.Tracks → ℝ) (u : j.Tracks) :=
  ∑ H ∈ C.powerset, B H u * j.tagFactor R T H u *
    (v^(R.mandatory T).card * (K^2*v)^H.card)

theorem dispatch_pair (he : j.Valid e) (hτ : 0 < τ) (hv : 0 ≤ v) (hk : 1 ≤ K)
    (hr : ∀ i, (R.pool i).card * v ≤ K) (ht : ∀ i, (T.pool i).card * v ≤ K)
    (hb : ∀ k ∈ A, ∀ H ⊆ C, ∀ u, 0 ≤ B k H u)
    (hD : 1 ≤ D)
    (hw : ∀ r : R.Pick, ∀ s : T.Pick, ∃ k ∈ A, ∃ H ⊆ C,
      j.flux e Y (fun x ↦
        j.pulse e Y (R.relay r) a hD (j.payment R W) x *
        j.pulse e Y (T.relay s) c hD (j.payment T V) x) ≤
      j.flux e (j.secondEnd Y R.tag k a c) (j.reverseWeight v R T r s k H (B k H))) :
    j.flux e Y (fun x ↦ j.dispatch e Y R a hD W x * j.dispatch e Y T c hD V x) ≤
      ∑ k ∈ A, j.flux e (j.secondEnd Y R.tag k a c) (j.jointOutput v K R T C (B k)) := by
  let Z := fun k ↦ j.secondEnd Y R.tag k a c
  let f := fun k H (r : R.Pick) (s : T.Pick) ↦
    j.flux e (Z k) (j.reverseWeight v R T r s k H (B k H))
  unfold dispatch
  rw [flux_mul]
  refine le_trans (sum_charge univ univ A C.powerset _ f ?_ ?_) ?_
  · intro k hk' H hh r _ s _
    exact flux_nn he hτ (Z k) (reverseWeight_nn hv (hb k hk' H (mem_powerset.mp hh)) r s k H)
  · intro r _ s _
    obtain ⟨k,ha,H,hh,hw'⟩ := hw r s
    exact ⟨k,ha,H,mem_powerset.mpr hh,hw'⟩
  refine sum_le_sum (fun k hk' ↦ ?_)
  unfold jointOutput
  rw [flux_finset]
  refine sum_le_sum (fun H hh ↦ ?_)
  unfold f
  rw [← flux_cross]
  exact flux_mono he hτ (reverseWeight_sum hv hk (hb k hk' H (mem_powerset.mp hh)) hr ht k H)

end PathGrid

end CoulombBEC
