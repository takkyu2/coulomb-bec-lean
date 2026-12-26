module

public import CoulombBEC.SignedStep
public import CoulombBEC.SiteRadius

/-!
# Fitting arbitrary bounded physical displacements on the torus
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

variable {δ C W L : ℝ}

theorem shift_xyz (ℓ : ℝ) (x : Space) :
    shiftBy ℓ x = axisShift ℓ (x 0) 0 + axisShift ℓ (x 1) 1 + axisShift ℓ (x 2) 2 := by
  funext a
  fin_cases a <;> simp [shiftBy,axisShift]

def overhead (W L : ℝ) := 3*W*(1+3*L)

theorem Infinitesimal.all (h : Infinitesimal b F δ C) (hf : MemLp F 2 volume)
    (hδ : 0 ≤ δ) (hc : 0 ≤ C) (hL : 0 ≤ L) (hl : Moving b F W L)
    (z : Site) (hw : siteRadius b.side z ≤ W) :
    Fitted b F z (3*W*δ) (3*W*C) (overhead W L*δ) := by
  let x := siteLift b.side z
  have hx (i : Fin 3) : |x i| ≤ W := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans ((lift_norm b.side_pos z).le.trans hw)
  have hW := (abs_nonneg _).trans (hx 0)
  have ha (i : Fin 3) := h.axis hf hδ hc hL hl i (hx i)
  have h01 := (ha 0).join (ha 1) hf (by positivity) (hl 0 _ (hx 0))
  have hlen := (len_step_join hf _ _).trans (add_le_add (hl 0 _ (hx 0)) (hl 1 _ (hx 1)))
  have h012 := h01.join (ha 2) hf (by positivity) hlen
  rw [← shift_xyz] at h012
  have he : shiftBy b.side x = z := lift_shift b.side_pos z
  rw [he] at h012
  unfold overhead
  convert h012 using 1 <;> ring

end Walk

end CoulombBEC
