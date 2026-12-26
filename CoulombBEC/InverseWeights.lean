module

public import CoulombBEC.SmoothInverse

/-!
# Fourth-power decay with a fifth power at a marked spectator
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

def inverseBudget (n : ℕ) := chainCost n invProfile (flatBudget n)

theorem inverseBudget_nn (n : ℕ) : 0 ≤ inverseBudget n :=
  chainCost_nn invProfile_regular (flatBudget_nn n) n

variable {N : ℕ} {ℓ σ : ℝ} {i j k : Fin N} {X : Torus N}

namespace ScalePoint
variable (x : ScalePoint N)

def scaledGap (i k : Fin N) := (x.r^2)⁻¹ • flatSq x.side i k

theorem scaledGap_smooth (i k : Fin N) : BoxSmooth x.side (x.scaledGap i k) :=
  (flatSq_smooth x.hl i k).scale _

theorem repel_local (hr : x.r = sep x.side i k x.pos) (hs : 0 < σ)
    (hp : 4*σ < x.r) :
    repel x.side σ i k =ᶠ[𝓝 x.pos] (x.r^4)⁻¹ • (invProfile ∘ x.scaledGap i k) := by
  have he := flat_compare x.hl i k x.pos
  rw [← hr] at he
  have hh := x.hr
  have hx : σ^2 < flatSq x.side i k x.pos := by nlinarith [he.1]
  have hy : x.r^2/32 < flatSq x.side i k x.pos := by nlinarith [he.1]
  have hz : flatSq x.side i k x.pos < 8*x.r^2 := by nlinarith [he.2]
  have hc := (flatSq_smooth x.hl i k).cont x.hl |>.continuousAt (x := x.pos)
  filter_upwards [hc.eventually (lt_mem_nhds hx),hc.eventually (lt_mem_nhds hy),
    hc.eventually (gt_mem_nhds hz)] with Y h₁ h₂ h₃
  change x.r^2/32 < flatSq x.side i k Y at h₂
  change flatSq x.side i k Y < 8*x.r^2 at h₃
  have hu : 0 < flatSq x.side i k Y := lt_trans (by positivity : 0 < x.r^2/32) h₂
  rw [repel,safeSq_off hs (le_of_lt h₁),Pi.smul_apply,smul_eq_mul,Function.comp_apply,
    scaledGap,Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,inv_mul_eq_div,
    invProfile_exact ((le_div_iff₀ (by positivity)).mpr (by linarith))
      ((div_le_iff₀ (by positivity)).mpr h₃.le)]
  field_simp

theorem inverse_weights (hr : x.r = sep x.side i k x.pos) (hs : 0 < σ)
    (hp : 4*σ < x.r) (n : ℕ) :
    x.size n (repel x.side σ i k) ≤ inverseBudget n / x.r^4 ∧
      ∀ b : Axis N, b.1 ≠ i → b.1 ≠ k → x.mark b n (repel x.side σ i k) = 0 := by
  have hh := x.hr
  have hr' := x.weights_congr (x.repel_local hr hs hp) n
  have hf := x.weights_scale (flatSq_smooth x.hl i k) (x.r^2)⁻¹ n
  have hm : x.size n (x.scaledGap i k) ≤ flatBudget n := by
    rw [scaledGap,hf.1,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),
      mul_comm]
    exact x.flat_size hr n
  have ht := x.comp_weights invProfile_regular (x.scaledGap_smooth i k) n hm
  have hw := x.weights_scale ((x.scaledGap_smooth i k).compose invProfile_regular.smooth)
    (x.r^4)⁻¹ n
  constructor
  · rw [hr'.1,hw.1,Real.norm_of_nonneg (by positivity),inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ht.1 (by positivity)
  intro b hi hk
  have ha := ht.2 b
  rw [scaledGap,hf.2,x.flat_mark_zero i k b hi hk,mul_zero,mul_zero] at ha
  rw [hr'.2,hw.2,scaledGap,le_antisymm ha (x.mark_nn _ _ _),mul_zero]

end ScalePoint

end CoulombBEC
