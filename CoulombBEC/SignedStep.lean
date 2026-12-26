module

public import CoulombBEC.RepeatMotion
public import CoulombBEC.ModelInverse

/-!
# From infinitesimal positive steps to a signed bounded displacement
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

def Infinitesimal (b : Box) (F : FieldFn b.N) (δ C : ℝ) :=
  ∀ a, ∀ᶠ t in 𝓝[>] (0:ℝ), Fitted b F (axisShift b.side t a) (t*δ) (t*C) (t*δ)

def Moving (b : Box) (F : FieldFn b.N) (W L : ℝ) :=
  ∀ (a : Fin 3) (t : ℝ), |t| ≤ W → len b (step b F (axisShift b.side t a)) ≤ L

variable {δ C W L x : ℝ}

theorem Infinitesimal.positive (h : Infinitesimal b F δ C) (hf : MemLp F 2 volume)
    (hδ : 0 ≤ δ) (hl : Moving b F W L) (a : Fin 3) (hx : 0 < x) (hw : x ≤ W) :
    Fitted b F (axisShift b.side x a) (x*δ) (x*C) (x*δ*(1+L)) := by
  have ht : Tendsto (fun n : ℕ ↦ x / n) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos hx (Nat.cast_pos.mpr hn)
  obtain ⟨n,hn,hh⟩ := ((eventually_gt_atTop 0).and (ht.eventually (h a))).exists
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have he : n*(x/n) = x := mul_div_cancel₀ x hp.ne'
  have hk (k : ℕ) (hk : k < n) :
      len b (step b F (axisShift b.side (k*(x/n)) a)) ≤ L := by
    apply hl
    rw [abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)*(x/n))]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le)
      (div_pos hx hp).le).trans (he.le.trans hw)
  simpa only [he] using repeat_motion hf a hδ (div_pos hx hp) hh n hk

theorem Infinitesimal.axis (h : Infinitesimal b F δ C) (hf : MemLp F 2 volume)
    (hδ : 0 ≤ δ) (hc : 0 ≤ C) (hL : 0 ≤ L) (hl : Moving b F W L)
    (a : Fin 3) (hw : |x| ≤ W) :
    Fitted b F (axisShift b.side x a) (W*δ) (W*C) (W*δ*(1+2*L)) := by
  have hW := (abs_nonneg _).trans hw
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [abs_of_neg hx] at hw
    have hp := neg_pos.mpr hx
    have hg := (h.positive hf hδ hl a (neg_pos.mpr hx) hw).reverse hf
      (by positivity) (hl a (-x) (by rwa [abs_neg,abs_of_neg hx]))
    rw [axis_neg,neg_neg] at hg
    apply hg.enlarge (mul_le_mul_of_nonneg_right hw hδ) (mul_le_mul_of_nonneg_right hw hc)
    exact le_trans (le_of_eq (by ring : -x*δ*(1+L) + -x*δ*L = -x*δ*(1+2*L)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hδ) (by positivity))
  · rw [hx,axis_zero]
    exact (fitted_zero ..).enlarge (by positivity) (by positivity) (by positivity)
  rw [abs_of_pos hx] at hw
  exact (h.positive hf hδ hl a hx hw).enlarge (mul_le_mul_of_nonneg_right hw hδ)
    (mul_le_mul_of_nonneg_right hw hc)
    (mul_le_mul (mul_le_mul_of_nonneg_right hw hδ) (by linarith) (by positivity) (by positivity))

end Walk

end CoulombBEC
