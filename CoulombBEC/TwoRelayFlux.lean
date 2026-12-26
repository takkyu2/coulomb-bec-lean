module

public import CoulombBEC.ReverseFlow

/-!
# Integrating the joint reverse comparison over the initial configuration
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Pairing

variable {b : Box} {τ e T L : ℝ} {j : PathGrid b τ} {P : j.Pairing}
    {S : Finset (Fin b.N)} {t : Finset Space} {W V B : j.Tracks → ℝ}

theorem Contacts.flux_pair (h : P.Contacts S T) (hv : j.Valid e)
    (hj : j.Prepared t P.wide T (movementPrice P.wide L))
    (hp : P.Steps) (hl : P.Local T) (hm : P.Regulated t L)
    (hb : ∀ u, 0 ≤ B u)
    (hw : ∀ y z u, P.Spliced S y z u → W y ≠ 0 → V z ≠ 0 →
      exp (P.cost h.subset t T L u) * (W y * V z) ≤ B u) :
    j.flux e P.base (fun x ↦ j.pulse e P.base P.one P.a P.large W x *
        j.pulse e P.base P.two P.c P.large V x) ≤
      j.flux e P.reverse.terminal B := by
  let G := fun X x ↦ j.pivot e P.base P.one P.a P.large W X x *
        j.pivot e P.base P.two P.c P.large V X x
  let f := fun X ↦ (P.fromPoint X).reverse
  have he : j.flux e P.base (fun x ↦ G (j.start (bringHome P.base x)) x) ≤
      𝔼 X, j.u X * 𝔼 u, B u * (f X).withPins e P.labels u := by
    rw [flux_start hv.1]
    exact expect_le_expect fun X _ ↦ mul_le_mul_of_nonneg_left
      (h.mixed hj hp hl hm hb hw e X) (hv.1.pos X).le
  rw [flux_layout hv.1 e P.reverse.terminal (P.one.next.trans P.two.next)
    B f P.labels P.reverse.radius (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)] at he
  refine he.trans (flux_mono hv hj.scale.clock.pos (fun u ↦ ?_))
  rw [bundle_eq]
  exact mul_le_of_le_one_right (hb _) (flag_le _)

end PathGrid.Pairing

end CoulombBEC
