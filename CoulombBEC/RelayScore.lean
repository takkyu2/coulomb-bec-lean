module

public import CoulombBEC.StartAverage

/-!
# Single-relay identity with the symmetric positive endpoint function
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ e M D : ℝ} {j : PathGrid b τ} {A : Relay (Fin b.N)}
    {a : j.Vertex} {Y : j.Point} {W : j.Tracks → ℝ}

def diagonal (j : PathGrid b τ) (Y : j.Point) (A : Relay (Fin b.N)) (a : j.Vertex)
    (hD : 1 ≤ D) (X : j.Point) : j.Pairing :=
  ⟨A,A,X,Y,0,a,a,0,0,D,hD,fun _ ↦ rfl⟩

def pivot (j : PathGrid b τ) (e : ℝ) (Y : j.Point) (A : Relay (Fin b.N)) (a : j.Vertex)
    (hD : 1 ≤ D) (W : j.Tracks → ℝ) (X : j.Point) (x : j.Tracks) :=
  let P := j.diagonal Y A a hD X
  j.score e A.labels P.proposal P.first W x

def pulse (j : PathGrid b τ) (e : ℝ) (Y : j.Point) (A : Relay (Fin b.N)) (a : j.Vertex)
    (hD : 1 ≤ D) (W : j.Tracks → ℝ) (x : j.Tracks) :=
  j.pivot e Y A a hD W (j.start (bringHome Y x)) x

def adjacent (j : PathGrid b τ) (Y : j.Point) (A : Relay (Fin b.N)) (a : j.Vertex)
    (D : ℝ) := ∀ i ∈ A.labels, j.within (D/128-1/128) (Y (A.next i))
      (Function.update Y A.tag a i)

def restricted (j : PathGrid b τ) (A : Relay (Fin b.N)) (W : j.Tracks → ℝ) (x : j.Tracks) :=
  W x * ∏ i ∈ A.labels, j.retained (x i)

theorem pulse_nn (hτ : 0 < τ) (hD : 1 ≤ D) (hw : ∀ x, 0 ≤ W x)
    (e : ℝ) (Y : j.Point) (A : Relay (Fin b.N)) (a : j.Vertex) (x : j.Tracks) :
    0 ≤ j.pulse e Y A a hD W x := j.score_nn hτ e _ _ _ hw x

theorem Fine.flux_pulse (hj : j.Fine M) (hu : GridEndpoint j.u) (hl : 1 ≤ b.side)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hs : τ ≤ tubeTime)
    (hD : 1 ≤ D) (hp : j.adjacent Y A a D) (e : ℝ) (W : j.Tracks → ℝ) :
    j.flux e Y (j.pulse e Y A a hD W) =
      j.flux e (Function.update Y A.tag a) (j.restricted A W) := by
  let f := j.diagonal Y A a hD
  let H := fun X ↦ (f X).first
  have he (X : j.Point) : (𝔼 x, j.pinnedPath e X Y x * j.pivot e Y A a hD W X x) =
      𝔼 y, W y * (H X).withPins e A.labels y := by
    have hh : (f X).steps A a := hp
    exact hj.single_identity hl hτ ht hs ((f X).changed_outside A a 0) W fun y hy _ _ hi ↦
      hh.proposal (z:=0) (fun _ hk ↦ Layout.reaches hτ hy hk) hi
  unfold pulse
  rw [flux_start hu e Y (j.pivot e Y A a hD W)]
  simp_rw [he]
  rw [flux_layout hu e (Function.update Y A.tag a) A.next W H A.labels
    (fun i ↦ if i ∈ A.labels then 1 else D) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  congr 1
  funext x
  unfold restricted bundle
  rw [prod_congr (s₂:=A.labels) (g:=fun i ↦ j.retained (x i)) rfl (fun i hi ↦ by
    simp only [hi,↓reduceIte,retained,activeTrack])]

end PathGrid

end CoulombBEC
