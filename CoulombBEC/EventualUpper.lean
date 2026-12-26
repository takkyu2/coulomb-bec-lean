module

public import CoulombBEC.CharacteristicError
public import CoulombBEC.Window

/-!
# Eventual upper bounds and convergence of the static error
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace CoulombBEC

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {x y : ι → ℝ} {a : ℝ}

def UpperAt (l : Filter ι) (x : ι → ℝ) (a : ℝ) : Prop :=
  ∀ b : ℝ, a < b → ∀ᶠ i in l, x i < b

theorem UpperAt.bound (hy : Tendsto y l (𝓝 a)) (hx : ∀ᶠ i in l, x i ≤ y i) :
    UpperAt l x a := by
  intro b hb
  filter_upwards [hy.eventually (gt_mem_nhds hb),hx] with i hi hj
  exact hj.trans_lt hi

theorem UpperAt.limit [m.NeBot] {z : κ → ℝ} (hz : Tendsto z m (𝓝 a))
    (hu : ∀ᶠ j in m, UpperAt l x (z j)) : UpperAt l x a := by
  intro b hb
  obtain ⟨j,hj,hb'⟩ := (hu.and (hz.eventually (gt_mem_nhds hb))).exists
  exact hj b hb'

theorem UpperAt.zero (hu : UpperAt l (fun i ↦ |x i|) 0) : Tendsto x l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  simpa only [Real.dist_eq,sub_zero,UpperAt] using hu

theorem charge_error_tendsto {B : ι → Box} {ψ : (i : ι) → Amp (B i).N}
    (h : ∀ i, Ground (B i) (ψ i)) (hl : ∀ᶠ i in l, 1 ≤ (B i).side)
    (hd : Tendsto (fun i ↦ (B i).density) l atTop) :
    Tendsto (fun i ↦ chargeError (B i) (ψ i)) l (𝓝 0) := by
  apply UpperAt.zero
  intro ε hε
  obtain ⟨D,hD⟩ := static_and_spread_small hε
  filter_upwards [hl,hd.eventually (eventually_ge_atTop D)] with i hi hj
  have hn : 0 ≤ chargeError (B i) (ψ i) :=
    div_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) (B i).vol_pos.le
  rw [abs_of_nonneg hn]
  exact (hD (B i) hi hj (ψ i) (h i)).1

end CoulombBEC
