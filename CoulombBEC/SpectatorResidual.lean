module

public import CoulombBEC.EndpointResidual
public import CoulombBEC.OrderedPairs

/-!
# Fourth derivatives at a label outside a pair
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {p : Wave} {δ R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}

def remoteCompression (b : Box) (R ε : ℝ) (p : Wave) (a : Axis b.N) (X : Torus b.N) :=
  ∑ e ∈ pairSet b.N, if a.1 ∈ spectators e.1 e.2 then
    compress b.side (closeFlow b R ε p e) a X else 0

namespace SmallBand
variable (h : SmallBand b.side R ε p)
include h

theorem remote_bound (hp : p ≠ 0) (a : Axis b.N) (X : Torus b.N) :
    ‖remoteCompression b R ε p a X‖ ≤ flowScale b p *
      (spillRow b R a.1 X + incident (tailSlice b.side R) a.1 X) := by
  classical
  have hs := nearSet_family b.side (ε/2) R X
  have hk := mul_le_mul_of_nonneg_left (hs.column_spill a.1 h.strict.le) (flowScale_pos b hp).le
  rw [← tailSlice_incident,mul_sum] at hk
  rw [remoteCompression]
  refine (norm_sum_le _ _).trans ?_
  have hr : nearSet b.side (ε/2) R X ⊆ pairSet b.N := filter_subset _ _
  rw [← sum_subset hr (f:=fun e ↦ ‖if a.1 ∈ spectators e.1 e.2 then
    compress b.side (closeFlow b R ε p e) a X else 0‖)
    (fun e he hn ↦ by simp [compress_zero (h.flow_off X e he hn) b.side a])]
  refine le_trans ?_ hk
  refine sum_le_sum fun e he ↦ ?_
  split
  · have hg := (h.local_pairs.estimates X e he (hs e he).1.pos).compress_bound a
    rw [← mul_div_assoc]
    exact hg
  simp

theorem compress_split (X : Torus b.N) (a : Axis b.N) :
    pD b.side a (closeJet b R ε p h).scalar X =
      (∑ j ∈ univ.erase a.1,
        (compress b.side (closeFlow b R ε p (a.1,j)) a X +
        compress b.side (closeFlow b R ε p (j,a.1)) a X)) + remoteCompression b R ε p a X := by
  rw [closeJet,combinePairs,compression_sum b.side_pos h.flow_smooth,Finset.sum_apply]
  exact pairSet_endpoints _ _

end SmallBand

end CoulombBEC
