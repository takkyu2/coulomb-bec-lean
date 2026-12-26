module

public import CoulombBEC.RayMovement

/-!
# Field control from the bare destinations, including a joint reverse arrangement
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ B e L : ℝ} {j : PathGrid b τ} {y : j.Point}
    {t : Finset Space} {I F : Finset (Fin b.N)} {z : Site} {x : j.Tracks} {D : j.Layout}

structure Checked (j : PathGrid b τ) (t : Finset Space) (I : Finset (Fin b.N))
    (y : j.Point) (z : Site) (L : ℝ) : Prop where
  nn : 0 ≤ L
  probes : ∀ v ∈ t, |fieldIncrement b z v (meshConfig y)| ≤ L
  target : rayCount b I (meshConfig y) z ≤ L

theorem Checked.managed (h : j.Checked t I y z L) (hl : 1 < b.side/2) (hd : 1 ≤ b.density)
    (hb : 1 ≤ B) (hr : ∀ i, D.radius i ≤ B)
    (hc : F.card ≤ 2) (he : j.Frozen F D.terminal y)
    (hx : D.withPins e I x ≠ 0) :
    j.Managed t I (bringHome D.terminal x) y z (movementPrice B L) := by
  have hp := movementPrice_ge B h.nn
  have hk := h.nn.trans hp
  have hu := le_mul_of_one_le_right hk hd
  refine ⟨hk,?_,?_,h.target.trans (hp.trans hu)⟩
  · simp only [finish,home_last]
    apply moved_probes hl hd h.nn hc _ z h.probes
    intro i hi
    change meshSite (D.terminal i) = meshSite (y i)
    rw [he i hi]
  intro k
  have ha (i) (hi : i ∈ I) (hf : i ∉ F) : siteRadius b.side
      (site (meshConfig y) i - site (meshConfig (j.mid (bringHome D.terminal x) k)) i) ≤ B := by
    change siteRadius b.side (meshSite (y i) - meshSite (j.mid _ k i)) ≤ B
    rw [mid_home,he i hf,map_add,sub_add_eq_sub_sub,sub_self,zero_sub,siteRadius_neg]
    exact (inTube.stay (Layout.active hx hi) (zero_lt_one.trans_le (D.pos i)) b.side_pos
      k.castSucc.succ).trans (by linarith only [hr i,hb])
  refine (rayCount_move (zero_le_one.trans hb) ha z).trans (le_trans ?_ hu)
  have hn : (F.card:ℝ) ≤ 2 := by exact_mod_cast hc
  unfold movementPrice
  linarith only [mul_le_mul_of_nonneg_left h.target (sq_nonneg (1+B)),hn,h.nn,
    cloudConstant_pos 0]

namespace Pairing

variable {P : j.Pairing}

structure Regulated (P : j.Pairing) (t : Finset Space) (L : ℝ) : Prop where
  base : ∀ i ∈ P.labels, j.Checked t P.labels P.base (P.center i) L
  first : j.Checked t P.labels P.base P.z L
  second : j.Checked t P.labels P.base P.w L

theorem Regulated.measured (h : P.Regulated t L) (hl : 1 < b.side/2) (hd : 1 ≤ b.density)
    (ha : P.Assignment D) (hc : F.card ≤ 2) (he : j.Frozen F D.terminal P.base)
    (hx : D.withPins e P.labels x ≠ 0) :
    P.Measured t (movementPrice P.wide L) (bringHome D.terminal x) := by
  have hw (i) : D.radius i ≤ P.wide := by
    rcases ha.width i with hi|hi <;> rw [hi]
    · exact P.large
  exact ⟨fun i hi ↦ (h.base i hi).managed hl hd P.large hw hc he hx,
    h.first.managed hl hd P.large hw hc he hx,h.second.managed hl hd P.large hw hc he hx⟩

theorem Regulated.undo (h : P.Regulated t L) (hl : 1 < b.side/2) (hd : 1 ≤ b.density)
    (hx : P.reverse.withPins e P.labels x ≠ 0) :
    P.Measured t (movementPrice P.wide L) (bringHome P.reverse.terminal x) := by
  refine h.measured hl hd P.back (F:={P.one.tag,P.one.other P.two}) ?_ ?_ hx
  · exact (card_insert_le ..).trans (by simp)
  intro i hi
  simp only [mem_insert,mem_singleton,not_or] at hi
  simp [reverse,Relay.reverseSites,Function.update_of_ne hi.1,Function.update_of_ne hi.2]

end Pairing
end PathGrid

end CoulombBEC
