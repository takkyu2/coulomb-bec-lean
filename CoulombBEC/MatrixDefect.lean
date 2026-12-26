module

public import CoulombBEC.NormalizedEndpoint
public import CoulombBEC.FiniteTwist

/-!
# Stability of the defect of a fixed vector under kernel and mesh approximation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {m : ℕ+} {c δ ε : ℝ} {F G : FieldFn N}
    {K : Torus N → Torus N → ℝ} {k : Sites N m → Sites N m → ℝ} {u : Sites N m → ℝ}

theorem RowFinite.sub (hk : RowFinite K) (hf : MemLp F 2 volume) (hg : MemLp G 2 volume) :
    kernelOp K (F-G) = kernelOp K F - kernelOp K G := by
  funext X
  simp only [kernelOp,Pi.sub_apply,mul_sub]
  exact integral_sub ((hk X).ofReal.integrable_mul hf) ((hk X).ofReal.integrable_mul hg)

theorem meshLift_sub (u v : Sites N m → ℝ) : meshLift (u-v) = meshLift u - meshLift v := by
  funext X
  simp only [meshLift,stepLift,Pi.sub_apply,Complex.ofReal_sub]

theorem KernelCap.compare (hc : KernelCap K c) (hd : 0 ≤ δ)
    (hk : CloseRows K k δ) (hu : rms u = 1) (hf : MemLp F 2 volume) :
    waveSize (meshLift (matAvg k u) - kernelOp K F) ≤
      δ + c * waveSize (meshLift u - F) := by
  have h := configuration_mesh m.val N
  have hv := meshLift_lp u
  refine (waveSize_triangle (meshLift_lp _) (hc.2 _ hv).1 (hc.2 _ hf).1).trans (add_le_add ?_ ?_)
  · change waveSize (stepLift _ (matAvg k u) - _) ≤ _
    rw [h.lift_matrix]
    have hi : RowFinite (stepRows (meshLabels m.val) k) :=
      fun X ↦ h.lp (k (meshLabels m.val X)) _
    simpa only [meshLift_size,hu,mul_one] using! kernelOp_error hi hc.1 hk hd hv
  · rw [← hc.1.sub hv hf]
    exact (hc.2 _ (hv.sub hf)).2

theorem KernelCap.defect (hc : KernelCap K c) (hd : 0 ≤ δ)
    (hk : CloseRows K k δ) (hu : rms u = 1) (hf : MemLp F 2 volume) :
    rms (matAvg k u - u) ≤ δ + (c+1) * waveSize (meshLift u-F) + waveSize (kernelOp K F-F) := by
  rw [← meshLift_size,meshLift_sub]
  have hm := (hc.2 _ hf).1
  have ht := waveSize_triangle (meshLift_lp (matAvg k u)) hm (meshLift_lp u)
  have hv := waveSize_triangle hm hf (meshLift_lp u)
  rw [waveSize_sub_swap F] at hv
  linarith only [ht,hv,hc.compare hd hk hu hf]

end CoulombBEC
