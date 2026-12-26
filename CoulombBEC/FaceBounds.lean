module

public import CoulombBEC.CellWeight

/-!
# Cell profiles admitted at either end of an elementary transfer
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

variable {g : Gate} {u v : j.Vertex → ℝ} {z w : Site} {K : ℝ}

structure Face (j : PathGrid b τ) (g : Gate) (K : ℝ) (z : Site) (u : j.Vertex → ℝ) : Prop where
  nn : ∀ a, 0 ≤ u a
  high : ∀ a, u a ≤ K * j.coverWeight g z a
  mean : (𝔼 a, u a) ≤ K

theorem last_face (hm : b.side/j.m.val ≤ 1) (hK : 1 ≤ K) (hg : coverScale g ≤ K)
    (z : Site) : j.Face g K z (j.coverWeight g z) :=
  ⟨j.coverWeight_nn g z,fun a ↦ le_mul_of_one_le_left (j.coverWeight_nn g z a) hK,
    (coverWeight_mean hm _ _).trans hg⟩

def buffer (g : Gate) (K : ℝ) := K * (g.capacity + 2)
def ceiling (g : Gate) (K : ℝ) := buffer g K * K

theorem buffer_nn (g : Gate) (hk : 0 ≤ K) : 0 ≤ buffer g K :=
  mul_nonneg hk (add_nonneg g.capacity_pos.le zero_le_two)

theorem ceiling_nn (g : Gate) (hk : 0 ≤ K) : 0 ≤ ceiling g K :=
  mul_nonneg (buffer_nn g hk) hk

namespace Face

open Turn

variable (h : j.Face g K z u)

include h

theorem inside {a : j.Vertex} (ha : u a ≠ 0) :
    siteRadius b.side (meshSite a-z) ≤ g.radius := by
  by_contra hn
  have he := h.high a
  simp only [coverWeight,reached,ite_eq_right hn,mul_zero] at he
  exact ha (le_antisymm he (h.nn a))

theorem active {Y : j.Point} {i : Fin b.N} (ha : u (Y i) ≠ 0) :
    i ∈ j.binAt Y g.radius z := in_bin.mpr (h.inside ha)

theorem peak (a : j.Vertex) : u a ≤ K*b.volume := by
  have hk : 0 ≤ K := (Finset.expect_nonneg (s:=univ) (fun a _ ↦ h.nn a)).trans h.mean
  refine (h.high a).trans (mul_le_mul_of_nonneg_left ?_ hk)
  exact mul_le_of_le_one_right b.vol_pos.le (by unfold reached; split <;> simp)

theorem norm (hk : 0 ≤ K) (hv : j.Face g K w v) :
    Controlled (N:=b.N) (limited u v (buffer g K)) (ceiling g K) :=
  limited_control h.nn hv.nn (buffer_nn _ hk) h.mean hv.mean

end Face

end PathGrid

end CoulombBEC
