module

public import CoulombBEC.LabeledRow

/-!
# All contacts and their predecessors lie in a strip of small transverse distance
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

open Curve

variable {b : Box} {τ D T : ℝ} {m : ℕ} {P Q : Curve b D m}
  {s t : Finset (Fin b.N)} {j : PathGrid b τ} {o u : j.Point}

variable {I S U : Finset (Fin b.N)} {L : ℝ} {C : Fin b.N → ℝ}

variable {X : j.Pairing} {l : Fin b.N → ℕ}

def threshold (D T : ℝ) := (1+D)*(2*D+2+2*T)
def widthCut (D T : ℝ) := threshold D T + 2*D
def widthNear (D T : ℝ) := widthCut D T + 4*D + 2*D*(2*D+2+2*T)

theorem threshold_pos (hd : 1 ≤ D) (ht : 0 < T) : 0 < threshold D T := by
  unfold threshold
  positivity

theorem cut_pos (hd : 1 ≤ D) (ht : 0 < T) : 0 < widthCut D T := by
  have := threshold_pos hd ht
  unfold widthCut
  positivity

theorem cut_near (hd : 1 ≤ D) (ht : 0 < T) : widthCut D T ≤ widthNear D T :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem within.spatial {x y : j.Vertex} (h : j.within T x y) :
    CoulombBEC.spatial b (meshSite x) (meshSite y) ≤ T := by
  rwa [within,gap,map_sub] at h

theorem contact_levels (hp : P.Together Q) {i k : ℕ}
    (hi : i ≤ m+1) (hk : k ≤ m+1) {x y : Site}
    (hx : spatial b (P.loc i) x ≤ D) (hy : spatial b (Q.loc k) y ≤ D)
    (h : spatial b x y ≤ 2+2*T) :
    P.sep Q i ≤ threshold D T ∧ P.sep Q k ≤ threshold D T := by
  have hd := P.pace
  have he : spatial b (P.loc i) (Q.loc k) ≤ 2*D+2+2*T := by
    linarith only [spatial.shift b (P.loc i) (Q.loc k) x y,hx,hy,h]
  constructor
  · exact (sep_cross hp hi hk).trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [P.sep_flip]
  rw [spatial.flip] at he
  exact (sep_cross hp.rev hk hi).trans (mul_le_mul_of_nonneg_left he (by positivity))

namespace Pairing

structure Routed (X : j.Pairing) (P Q : Curve b D m) (l : Fin b.N → ℕ) : Prop where
  along : P.Together Q
  one : j.LabeledRow P X.one X.base X.a l
  two : j.LabeledRow Q X.two X.base X.c l
  advance : ∀ i ∈ X.one.labels, l (X.one.next i) = if i = X.one.tag then 1 else l i+1

open scoped Classical in
def strip (X : j.Pairing) (P Q : Curve b D m) (l : Fin b.N → ℕ) (R : ℝ) :=
  X.labels.filter fun i ↦ P.sep Q (l i) ≤ R

theorem mem_strip {R : ℝ} {i : Fin b.N} :
    i ∈ X.strip P Q l R ↔ i ∈ X.labels ∧ P.sep Q (l i) ≤ R := mem_filter

theorem strip_sub (X : j.Pairing) (P Q : Curve b D m) (l : Fin b.N → ℕ) (R : ℝ) :
    X.strip P Q l R ⊆ X.labels := filter_subset ..

theorem strip_mono {R R' : ℝ} (h : R ≤ R') :
    X.strip P Q l R ⊆ X.strip P Q l R' := fun _ hi ↦
  mem_strip.mpr ⟨(mem_strip.mp hi).1,(mem_strip.mp hi).2.trans h⟩

end Pairing

end PathGrid

end CoulombBEC
