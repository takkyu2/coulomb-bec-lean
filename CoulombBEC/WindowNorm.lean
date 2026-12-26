module

public import CoulombBEC.WalkMass

/-!
# Spatial L² triangle and domination adapted to a restricted tag
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ B C D : ℝ} {j : PathGrid b τ}
  {F G : j.Vertex → ℝ}

theorem SpatialBound.iff_rms (F : j.Vertex → ℝ) (hc : 0 ≤ C) :
    SpatialBound b.side C F ↔ √b.volume * rms F ≤ C := by
  have hn := mul_nonneg (sqrt_nonneg b.volume) (rms_nn F)
  rw [← sq_le_sq₀ hn hc,mul_pow,sq_sqrt b.vol_pos.le,rms_sq]
  rfl

theorem SpatialBound.sum {F G : j.Vertex → ℝ}
    (hf : SpatialBound b.side C F) (hg : SpatialBound b.side D G) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    SpatialBound b.side (C+D) (fun a ↦ F a + G a) := by
  rw [SpatialBound.iff_rms (j:=j) _ hc] at hf
  rw [SpatialBound.iff_rms (j:=j) _ hd] at hg
  rw [SpatialBound.iff_rms (j:=j) _ (add_nonneg hc hd)]
  exact (mul_le_mul_of_nonneg_left (rms_add F G) (sqrt_nonneg b.volume)).trans
    (by rw [mul_add]; exact add_le_add hf hg)

theorem SpatialBound.dominated {F G : j.Vertex → ℝ}
    (hf : SpatialBound b.side C F) (hh : ∀ a, |G a| ≤ F a) : SpatialBound b.side C G := by
  refine le_trans (mul_le_mul_of_nonneg_left (expect_le_expect fun a _ ↦ ?_) b.vol_pos.le) hf
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hh a) 2

structure WindowNorm (j : PathGrid b τ) (B : ℝ) (F : j.Vertex → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  square : SpatialBound b.side C (j.trimPotential B F)
  below : ∀ a, siteRadius b.side (meshSite a) ≤ B/8 → -C ≤ F a

namespace WindowNorm

theorem zero (j : PathGrid b τ) (B : ℝ) : WindowNorm j B (fun _ ↦ 0) 0 := by
  refine ⟨le_rfl,?_,by simp⟩
  simp [SpatialBound,PathGrid.trimPotential]

theorem mono (h : WindowNorm j B F C) (hle : C ≤ D) : WindowNorm j B F D :=
  ⟨h.nonneg.trans hle,h.square.trans (pow_le_pow_left₀ h.nonneg hle _),
    fun a ha ↦ (neg_le_neg hle).trans (h.below a ha)⟩

theorem add (h : WindowNorm j B F C) (g : WindowNorm j B G D) :
    WindowNorm j B (fun a ↦ F a + G a) (C+D) := by
  refine ⟨add_nonneg h.nonneg g.nonneg,?_,fun a ha ↦ by
    rw [neg_add]; exact add_le_add (h.below _ ha) (g.below _ ha)⟩
  have he := SpatialBound.sum (j:=j) h.square g.square h.nonneg g.nonneg
  refine SpatialBound.dominated (j:=j) he (fun a ↦ ?_)
  simp only [PathGrid.trimPotential]
  split <;> simp [abs_add_le]

end WindowNorm

end CoulombBEC
