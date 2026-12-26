module

public import CoulombBEC.NearDefect

/-!
# Summing precisely the nearby core defects in a moving window
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ M B T : ℝ} {j : PathGrid b τ} {o : j.Vertex} {z : Site}

def localCorePrice (B T : ℝ) := corePrice B / halfTail 3 (T+2)

theorem localCorePrice_pos (B : ℝ) (ht : 1 ≤ T) : 0 < localCorePrice B T :=
  div_pos (corePrice_pos _) (halfTail_pos _ (by linarith))

def PathGrid.Covers (j : PathGrid b τ) (o : j.Vertex) (z : Site) (B T : ℝ) :=
  siteRadius b.side (meshSite o - z) + B/8 ≤ T

theorem PathGrid.Covers.inside (h : j.Covers o z B T) {a : j.Vertex}
    (ha : siteRadius b.side (meshSite a) ≤ B/8) :
    siteRadius b.side (meshSite (o+a)-z) ≤ T := by
  rw [map_add,show meshSite o + meshSite a - z = meshSite o - z + meshSite a by abel]
  exact (siteRadius_add b.side_pos _ _).trans ((add_le_add le_rfl ha).trans h)

theorem PathGrid.Fine.defect_local (h : j.Fine M) (hs : j.Sized B) (hb : 0 < B)
    (hl : 1 < b.side/2) (ht : 1 ≤ T) (hr : 0 < j.cap) (hu : j.cap ≤ 1)
    (ho : j.Covers o z B T) (x : j.Vertex) :
    WindowNorm j B (j.excessAt (x-o))
      (localCorePrice B T * halfTail 3 (siteRadius b.side (meshSite x-z))) := by
  have he := halfTail_pos 3 (radius_nn b.side_pos (meshSite x-z))
  rcases le_or_gt (siteRadius b.side (meshSite x-z)) (T+2) with hx|hx
  · have hh := reached_half b.side_pos (show 0 ≤ T+2 by linarith) (meshSite x-z)
    rw [reached,ite_eq_left hx,mul_one] at hh
    refine (h.core_bound hs hb hl _).mono ?_
    exact le_trans (le_of_eq (div_mul_cancel₀ (corePrice B)
      (halfTail_pos 3 (show 0 ≤ T+2 by linarith)).ne').symm)
        (mul_le_mul_of_nonneg_left hh (localCorePrice_pos B ht).le)
  have hm (a : j.Vertex) (ha : siteRadius b.side (meshSite a) ≤ B/8) :
      |j.excessAt (x-o) a| ≤ 0 := by
    have hz := siteRadius_sub b.side_pos (meshSite x) z (meshSite (o+a))
    rw [radius_flip b.side z (meshSite (o+a)),radius_flip b.side (meshSite x) (meshSite (o+a))] at hz
    have hp : 2 < siteRadius b.side (meshSite (a-(x-o))) := by
      rw [show a-(x-o)=o+a-x by abel,map_sub]
      linarith only [ho.inside ha,hz,hx]
    rw [excessAt,rhoGreen,center,center_far hl hr hu hp,sub_self,abs_zero]
  exact (hs.bounded hb le_rfl hm).mono
    (by rw [zero_mul]; exact (mul_pos (localCorePrice_pos B ht) he).le)

theorem PathGrid.Fine.singular_part (h : j.Fine M) (hs : j.Sized B) (hb : 0 < B)
    (hl : 1 < b.side/2) (ht : 1 ≤ T) (hr : 0 < j.cap) (hu : j.cap ≤ 1)
    (ho : j.Covers o z B T) (x : j.Point) (s : Finset (Fin b.N)) :
    WindowNorm j B (fun a ↦ (∑ i ∈ s, j.excessAt (x i-o) a) / b.density)
      (localCorePrice B T * localDensity b z (meshConfig x)) := by
  have he := WindowNorm.total (G:=fun i ↦ j.excessAt (x i-o))
    (v:=fun i ↦ localCorePrice B T * halfTail 3 (siteRadius b.side (meshSite (x i)-z))) s
    (fun i _ ↦ h.defect_local hs hb hl ht hr hu ho _)
  simp only [div_eq_inv_mul]
  refine (he.scale (inv_pos.mpr b.density_pos).le).mono ?_
  rw [← mul_sum,localDensity,div_eq_inv_mul,mul_left_comm b.density⁻¹]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun i _ _ ↦ (halfTail_pos _ (radius_nn b.side_pos (meshSite (x i)-z))).le))
    (inv_pos.mpr b.density_pos).le) (localCorePrice_pos B ht).le

end CoulombBEC
