module

public import CoulombBEC.SparseChange
public import CoulombBEC.LocalExcess

/-!
# The one-particle potential with all other travellers at their reference positions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ M B T A : ℝ} {j : PathGrid b τ} {o : j.Vertex} {z : Site}
    {I : Finset (Fin b.N)} {x y : j.Point} {t : Finset Space}

def exteriorPrice (B T : ℝ) :=
  (1/2) * (smoothPrice T * windowFactor B + localCorePrice B T)

theorem exteriorPrice_pos (B : ℝ) (ht : 1 ≤ T) : 0 < exteriorPrice B T :=
  mul_pos (by norm_num) (add_pos (mul_pos (smoothPrice_pos ht) (windowFactor_pos _))
    (localCorePrice_pos _ ht))

namespace PathGrid

def externalAt (j : PathGrid b τ) (I : Finset (Fin b.N)) (i : Fin b.N)
    (x y : j.Point) (u : j.Vertex) :=
  ((∑ k ∈ Iᶜ, j.rhoGreen (u - x k)) + ∑ k ∈ I.erase i, j.center (u - y k)) /
    (2*b.density)

def anchor (j : PathGrid b τ) (I : Finset (Fin b.N)) (i : Fin b.N)
    (x y : j.Point) (z : Site) :=
  sparseBase b I i (meshConfig x) (meshConfig y) z / 2

def exterior (j : PathGrid b τ) (I : Finset (Fin b.N)) (i : Fin b.N)
    (x y : j.Point) (o : j.Vertex) (z : Site) (a : j.Vertex) :=
  j.externalAt I i x y (o+a) - j.anchor I i x y z

theorem center_eq (j : PathGrid b τ) (a c : j.Vertex) :
    j.center (a-c) = centerKernel b (meshSite c - meshSite a) := by
  rw [center,map_sub,← center_even,neg_sub]

theorem exterior_eq (j : PathGrid b τ) (I : Finset (Fin b.N)) (i : Fin b.N)
    (x y : j.Point) (o : j.Vertex) (z : Site) :
    j.exterior I i x y o z = fun a ↦ (1/2) *
      ((sparseBase b I i (meshConfig x) (meshConfig y) (meshSite (o+a)) -
        sparseBase b I i (meshConfig x) (meshConfig y) z) +
      (∑ k ∈ Iᶜ, j.excessAt (x k-o) a) / b.density) := by
  funext a
  have he (k : Fin b.N) : a-(x k-o)=o+a-x k := by abel
  simp only [exterior,externalAt,anchor,excessAt,he,center_eq,sum_sub_distrib,
    sparseBase,sourceLayer]
  change ((∑ k ∈ Iᶜ, j.rhoGreen (o+a-x k)) +
      ∑ k ∈ I.erase i, centerKernel b (site (meshConfig y) k - meshSite (o+a))) /
      (2*b.density) - _ = _
  have hh (k : Fin b.N) : meshSite (x k) = site (meshConfig x) k := rfl
  simp only [hh]
  ring

theorem Fine.exterior (h : j.Fine M) (hs : j.Sized B) (hb : 0 < B)
    (hl : 3*T < b.side/2) (ht : 1 ≤ T) (hr : 0 < j.cap) (hu : j.cap ≤ 1)
    (ho : j.Covers o z B T) (hn : ProbeNet t)
    (hf : SourceControl b t I (meshConfig x) (meshConfig y) z A) (i : Fin b.N) :
    WindowNorm j B (j.exterior I i x y o z) (exteriorPrice B T * A) := by
  have hg := hs.bounded hb (mul_nonneg (smoothPrice_pos ht).le hf.nn)
    (G:=fun a ↦ sparseBase b I i (meshConfig x) (meshConfig y) (meshSite (o+a)) -
        sparseBase b I i (meshConfig x) (meshConfig y) z)
    (fun a ha ↦ hf.change ht hl hn i (ho.inside ha))
  have hu' := (h.singular_part hs hb (by linarith) ht hr hu ho x Iᶜ).mono
    (mul_le_mul_of_nonneg_left hf.density (localCorePrice_pos _ ht).le)
  rw [exterior_eq]
  exact ((hg.add hu').scale (D:=1/2) (by norm_num)).mono (by unfold exteriorPrice; exact le_of_eq (by ring))

end PathGrid

end CoulombBEC
