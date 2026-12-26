module

public import CoulombBEC.MotionBudget
public import CoulombBEC.FlowEntry

/-!
# An active transport component requires a second particle in the cutoff ball
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

variable {ε : ℝ} {X : Torus b.N} {i j : Fin b.N}

theorem occupied (h : i ≠ j) (hr : 0 < sep b.side i j X) (hs : sep b.side i j X ≤ R) :
    1 ≤ R * incident (ballKernel b.side R 1) i X := by
  have hx : siteRadius b.side (relativeSite i j X) ∈ Set.Ioc (0:ℝ) R := ⟨hr,hs⟩
  have he : 0 < R := hr.trans_le hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun k ↦ ballKernel b.side R 1 (relativeSite i k X)) (fun _ _ ↦ ballKernel_nn ..)
    (mem_erase.mpr ⟨h.symm,mem_univ _⟩)) he.le)
  rw [ballKernel,ballPower,Set.indicator_of_mem hx,pow_one]
  change 1 ≤ R * (sep b.side i j X / sep b.side i j X ^ 2)
  field_simp
  exact hs

theorem active (h : SmallBand b.side R ε p) (a : Axis b.N)
    (hx : (closeJet b R ε p h).val a X ≠ 0) :
    1 ≤ R * incident (ballKernel b.side R 1) a.1 X := by
  by_contra hn
  apply hx
  rw [closeJet,h.local_pairs.val_near]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  obtain ⟨hu,hv⟩ := nearSet_family _ _ _ _ _ hij
  have h₁ : a.1 ≠ i := by
    intro he
    rw [he] at hn
    exact hn (occupied hu.ne hu.pos hv)
  have h₂ : a.1 ≠ j := by
    intro he
    rw [he] at hn
    have hy := hu.pos
    rw [sep_swap] at hy hv
    exact hn (occupied hu.ne.symm hy hv)
  exact congrFun (flow_zero_spectator (b:=b) (mem_spectators.mpr ⟨h₂,h₁⟩) R ε p a.2) X

def moving (R t : ℝ) := motionCoeff 1 t * 1536 * R^3

theorem active_value (h : SmallBand b.side R ε p) (hp : p ≠ 0) (X : Torus b.N) (a : Axis b.N) :
    ‖(closeJet b R ε p h).val a X‖^2 ≤
      moving R (energy b.side p)^2 * (incident (ballKernel b.side R 1) a.1 X / b.density)^2 := by
  by_cases hx : (closeJet b R ε p h).val a X = 0
  · rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hu := flowScale_pos b hp
  have hc := (h.local_pairs.value hu.le X a).trans
    (le_mul_of_one_le_right (by positivity) (active h a hx))
  refine (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans_eq ?_
  rw [flow_scale,moving,← mul_pow]
  unfold motionCoeff
  ring

end Zoom

end CoulombBEC
