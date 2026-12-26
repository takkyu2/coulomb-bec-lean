module

public import CoulombBEC.ShortRate
public import CoulombBEC.CurrentError

/-!
# An estimate from below the peak using the one-sided third moment
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {p : Wave} {S : Set (Amp b.N)}

theorem hasSum_ordered {ι : Type*} {f g : ι → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hle : ∀ i, f i ≤ g i) (hg : HasSum g b) : a ≤ b := by
  rw [← hf.tsum_eq,← hg.tsum_eq]
  exact hf.summable.tsum_le_tsum hle hg.summable

def belowPeak (e w x : ℝ) := if w ≤ e then w * ((w-e)*x)^2 else 0

theorem belowPeak_le {w : ℝ} (hw : 0 ≤ w) (e x : ℝ) :
    0 ≤ belowPeak e w x ∧ belowPeak e w x ≤ w * ((w-e)*x)^2 := by
  unfold belowPeak
  split <;> constructor <;> first | exact le_rfl | positivity

theorem below_moment {w e τ : ℝ} (hw : 0 ≤ w) (he : 0 ≤ e) (ht : 0 < τ) (x : ℝ) :
    τ * (w * ((w-e)*x)^2) ≤ τ * (w^3 * x^2 + (τ-1)*e^2 * (w*x^2)) + belowPeak e w x := by
  unfold belowPeak
  split
  · linear_combination w*x^2 * sq_nonneg (w-e+τ*e)
  · rename_i hh
    have hc : 0 ≤ w-e := sub_nonneg.mpr (le_of_not_ge hh)
    have h1 : 0 ≤ 2*τ*w*e*(w-e)*x^2 := by positivity
    have h2 : 0 ≤ τ^2*w*e^2*x^2 := by positivity
    linarith only [h1,h2]

def lowSpread (b : Box) (ψ : Amp b.N) (p : Wave) (S : Set (Amp b.N)) :=
  ∑' i : S, belowPeak (peak b.side p) (gap b ψ i.val) (dot i.val (densityMode p ψ))

theorem lowSpread_sum (h : Ground b ψ) (hc : Complete b S) (hp : p ≠ 0) :
    HasSum (fun i : S ↦ belowPeak (peak b.side p) (gap b ψ i.val)
      (dot i.val (densityMode p ψ))) (lowSpread b ψ p S) := by
  exact ((spread_sum h hc hp).summable.of_nonneg_of_le (fun i ↦
    (belowPeak_le (h.gap_nonneg hc.1 i) _ _).1) (fun i ↦
    (belowPeak_le (h.gap_nonneg hc.1 i) _ _).2)).hasSum

theorem third_sum_unscaled (h : Ground b ψ) (hc : Complete b S) (p : Wave) :
    HasSum (fun i : S ↦ gap b ψ i.val^3 * dot i.val (densityMode p ψ)^2)
      (currentForm b ψ p) := by
  have hn := b.num_pos
  have he := (response_third h hc p).mul_left (b.N:ℝ)
  rw [mul_div_cancel₀ _ hn.ne'] at he
  refine he.congr_fun fun i ↦ ?_
  rw [weightAt]
  field_simp

theorem spread_from_low (h : Ground b ψ) (hc : Complete b S) (hd : 1 ≤ b.density)
    (hp : p ≠ 0) {τ : ℝ} (ht : 0 < τ) :
    τ * (b.N * energy b.side p * spread b ψ p S) ≤
      τ * (b.N * energy b.side p * (6*staticConstant*energy b.side p/b.density +
        τ * peak b.side p^2)) + lowSpread b ψ p S := by
  have hx := hc.energy_parseval h (h.1.density p) (h.2.1.density p)
  rw [signed_fsum h.eigen (Or.inl h.even)] at hx
  have hv := (((third_sum_unscaled h hc p).add
    (hx.mul_left ((τ-1)*peak b.side p^2))).mul_left τ).add (lowSpread_sum h hc hp)
  have hu := hasSum_ordered ((spread_sum h hc hp).mul_left τ) (fun i ↦
    below_moment (h.gap_nonneg hc.1 i) (peak_pos _ _).le ht _) hv
  refine hu.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ ht.le) le_rfl)
  linear_combination h.third_single hd hp

end CoulombBEC
