module

public import CoulombBEC.Acceleration
public import CoulombBEC.LinearForce

/-!
# The stress seen by the longitudinal spectral measure with the fifth moment avoided
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {p : Wave} {S : Set (Amp b.N)}
    {P : ℝ}

theorem densityForce_eq (b : Box) (hP : 0 < P) (p : Wave) (ψ : Amp b.N) :
    densityForce b P p ψ = smoothForce b P p ψ := by
  ext x
  have hh (q : Wave) (hq : q ∉ waveBall b P) :
      projected b.side P p q * densityMode (p-q) (densityMode q ψ) x = 0 := by
    rw [waveBall_mem] at hq
    rw [projected,forceTaper_support hP (le_of_not_ge hq),mul_zero,zero_mul]
  change (∑' q, projected b.side P p q * densityMode (p-q) (densityMode q ψ) x) / b.N = _
  rw [tsum_eq_sum hh,smoothForce,pairProbe_eq,Pi.smul_apply,Finset.sum_apply]
  simp only [pairAt_density,Pi.smul_apply,smul_eq_mul,one_div,inv_mul_eq_div]

theorem force_domain {f : Amp b.N} (hf : Domain b.side f) (P : ℝ) (p : Wave) :
    Domain b.side (smoothForce b P p f) := (hf.probe _ _ _).scalar _

theorem Ground.stress_line (h : Ground b ψ) (hc : Family b S)
    (hP : 0 < P) (p : Wave) (i : S) :
    shortStress b P p ψ i.val + dot i.val (forceDifference b P p ψ) =
    (gap b ψ i.val ^ 2 - peak b.side p ^ 2) * dot i.val (densityMode p ψ) := by
  rw [forceDifference,dot_sub (hc.eigen i).1 (force_domain h.1 _ _) (h.1.density _),
    shortStress,densityForce_eq b hP,h.acceleration_line hc p i]
  ring

theorem spread_sum (h : Ground b ψ) (hc : Complete b S) (hp : p ≠ 0) :
    HasSum (fun i : S ↦ gap b ψ i.val *
      ((gap b ψ i.val - peak b.side p) * dot i.val (densityMode p ψ))^2)
      ((b.N:ℝ)* energy b.side p * spread b ψ p S) := by
  have ht := energy_pos b.side_pos hp
  have hn := b.num_pos
  rw [(spread_integral h hc p).2,mul_assoc,mul_div_cancel₀ _ ht.ne']
  refine ((shifted_moment h hc p (peak b.side p)).mul_left (b.N:ℝ)).congr_fun fun i ↦ ?_
  rw [weightAt]
  field_simp

theorem filtered_pair {e w x A B : ℝ} (he : 0 < e) (hw : 0 ≤ w)
    (hs : A + B = (w^2 - e^2) * x) :
    filteredWeight e w * A^2 ≤ 2 * (w * ((w-e)*x)^2 + e⁻¹^2 * (w * B^2)) ∧
    w * ((w-e)*x)^2 ≤ 2 * (filteredWeight e w * A^2 + e⁻¹^2 * (w * B^2)) := by
  have hn : 0 ≤ filteredWeight e w := by unfold filteredWeight; positivity
  have hu : filteredWeight e w * B^2 ≤ e⁻¹^2 * (w * B^2) := by
    have hb : filteredWeight e w ≤ w/e^2 := div_le_div_of_nonneg_left hw (by positivity)
      (pow_le_pow_left₀ he.le (le_add_of_nonneg_left hw) 2)
    exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq (by ring)
  have ha : filteredWeight e w * (A+B)^2 = w * ((w-e)*x)^2 := by
    rw [hs,filteredWeight,sq_sub_sq]
    field_simp
  rw [← ha]
  constructor
  · linarith only [hu,mul_le_mul_of_nonneg_left (sq_sub_bound (A+B) B) hn]
  · linarith only [hu,mul_le_mul_of_nonneg_left (sq_sum_bound A B) hn]

theorem Ground.filtered_bound (h : Ground b ψ) (hc : Complete b S)
    (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (hp : p ≠ 0)
    (hP : 0 < P) (hu : energy b.side p ≤ P^2) :
    Summable (fun i : S ↦ filteredWeight (peak b.side p) (gap b ψ i.val) *
      shortStress b P p ψ i.val ^ 2) ∧
    (b.N:ℝ) * energy b.side p * spread b ψ p S ≤
      2 * (stressSum b P p ψ S + (peak b.side p)⁻¹^2 *
        (b.N * energy b.side p * forceError b.density P (energy b.side p))) := by
  let e := peak b.side p
  let A (i : S) := filteredWeight e (gap b ψ i.val) * shortStress b P p ψ i.val ^ 2
  let B (i : S) := e⁻¹^2 * (gap b ψ i.val * dot i.val (forceDifference b P p ψ)^2)
  have ht := spread_sum h hc hp
  obtain ⟨hf,hb⟩ := h.force_regular hP hp hu
  have hh : HasSum B (e⁻¹^2 * shiftForm b.side (form b.side ψ)
      (forceDifference b P p ψ) (forceDifference b P p ψ)) :=
    (hc.energy_parseval h hf hb).mul_left _
  have ha (i : S) := filtered_pair (peak_pos b.side p)
    (show 0 ≤ gap b ψ i.val from h.gap_nonneg hc.1 i) (h.stress_line hc.1 hP p i)
  have hs : Summable A := ((ht.add hh).mul_left 2).summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (div_nonneg (h.gap_nonneg hc.1 i) (sq_nonneg _)) (sq_nonneg _))
    (fun i ↦ (ha i).1)
  refine ⟨hs,?_⟩
  have hm := ((hs.hasSum.add hh).mul_left 2)
  have he := ht.summable.tsum_le_tsum (fun i ↦ (ha i).2) hm.summable
  rw [ht.tsum_eq,hm.tsum_eq] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h.linear_force hl hd hp hP hu) (sq_nonneg _))) (by norm_num))

end CoulombBEC
