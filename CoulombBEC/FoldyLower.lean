module

public import CoulombBEC.StaticDeficit
public import CoulombBEC.Increment

/-!
# Canonical Foldy lower bound by variational finite differences
-/

@[expose] public section
noncomputable section
open Real Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {u v ε : ℝ}

def margin (b : Box) (ε : ℝ) :=
  b.volume * slopeCost / b.density + ε * (b.volume * shellConstant)

theorem step_loss {r : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hv : u ≤ r ^ 4)
    (he : 0 < ε) (hw : r ^ 4 - u ≤ ε ^ 4) :
    (r ^ 4 - u) ^ 2 / r ^ 3 ≤ (r ^ 4 - u) * ε := by
  rw [div_le_iff₀ (pow_pos hr 3), mul_assoc, sq (r ^ 4 - u)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hv)
  rcases le_total r ε with h | h
  · exact (sub_le_self _ hu).trans (by
      rw [show r ^ 4 = r * r ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right h (by positivity))
  exact hw.trans (by
    rw [show ε ^ 4 = ε * ε ^ 3 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le h 3) he.le)

theorem variational_step (hd : 1 ≤ b.density) (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) (he : 0 < ε) (hw : v - u ≤ ε ^ 4)
    (hi : ∀ φ : Amp b.N, Domain b.side φ → Boson φ → mass φ = 1 →
      foldy b.side u - u * margin b ε ≤ coupled b.side u φ)
    (hψ : Domain b.side ψ) (hb : Boson ψ) (hm : mass ψ = 1) :
    foldy b.side v - v * margin b ε ≤ coupled b.side v ψ := by
  obtain ⟨r, hr, rfl⟩ := fourth_root (hu.trans_lt huv)
  have hr' : r ≤ 1 := by
    by_contra! hgt
    exact (one_lt_pow₀ hgt (show 4 ≠ 0 by decide)).not_ge hv
  obtain ⟨φ, hφ⟩ := ground_exists (b.rescale hr)
  refine le_trans ?_ (coupled_min hr hφ ψ hψ hb hm)
  have hdφ : Domain b.side φ := Domain.unscale (ℓ := b.side) hφ.1 hr
  have h1 := hi φ hdφ hφ.2.1 hφ.2.2.1
  have h2 := mul_le_mul_of_nonneg_left (scaled_tangent_lower (b := b) hr hr' hφ hd)
    (sub_nonneg.mpr huv.le)
  have h3 := foldy_increment b.side_pos hr hu
  have h4 := mul_le_mul_of_nonneg_right (step_loss hr hu huv.le he hw)
    (mul_pos b.vol_pos shellConstant_pos).le
  change _ ≤ _ * (b.volume * shellConstant) at h3
  change _ ≤ coupled b.side (r ^ 4) (φ : Amp b.N)
  unfold coupled margin at *
  linear_combination (norm := ring_nf!) h1 + h2 + h3 + h4
  exact le_rfl

theorem by_mesh (hd : 1 ≤ b.density) (he : 0 < ε) {w : ℝ} (hw : 0 < w)
    (hs : w ≤ ε ^ 4) (n : ℕ) (hn : (n : ℝ) * w ≤ 1)
    (ψ : Amp b.N) (hψ : Domain b.side ψ) (hb : Boson ψ) (hm : mass ψ = 1) :
    foldy b.side (n * w) - (n * w) * margin b ε ≤ coupled b.side (n * w) ψ := by
  induction n generalizing ψ with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, foldy_zero, sub_zero, coupled, add_zero]
      using kinetic_nonneg b.side ψ
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hn ⊢
    exact variational_step hd (mul_nonneg (Nat.cast_nonneg n) hw.le) (by linarith) hn he
      (by linarith) (ih (by linarith)) hψ hb hm

theorem foldy_lower_coupled (hd : 1 ≤ b.density) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hψ : Domain b.side ψ) (hb : Boson ψ) (hm : mass ψ = 1) :
    foldy b.side v - v * (b.volume * slopeCost / b.density) ≤ coupled b.side v ψ := by
  rcases hv.eq_or_lt with h | hv
  · rw [← h, foldy_zero, zero_mul, sub_zero, coupled, zero_mul, add_zero]
    exact kinetic_nonneg _ _
  have hh (ε : ℝ) (he : 0 < ε) : foldy b.side v - v * margin b ε ≤ coupled b.side v ψ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (v / ε ^ 4)
    have hn' := (div_pos hv (pow_pos he 4)).trans hn
    have hstep : v / n ≤ ε ^ 4 := by
      rw [div_le_iff₀' hn']
      exact (div_lt_iff₀ (pow_pos he 4)).mp hn |>.le
    have hfix := mul_div_cancel₀ v hn'.ne'
    have ha := by_mesh (b := b) hd he (div_pos hv hn') hstep n (hfix.trans_le hv') ψ hψ hb hm
    rwa [hfix] at ha
  have ht : Tendsto (fun ε ↦ foldy b.side v - v * margin b ε) (𝓝[>] 0)
      (𝓝 (foldy b.side v - v * (b.volume * slopeCost / b.density))) := by
    have ha : Continuous (fun ε ↦ foldy b.side v - v * margin b ε) := by
      unfold margin; fun_prop
    simpa [margin] using ha.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  exact le_of_tendsto ht (eventually_mem_nhdsWithin.mono fun _ he ↦ hh _ he)

theorem foldy_lower (h : Ground b ψ) (hd : 1 ≤ b.density) :
    foldy b.side 1 - b.volume * slopeCost / b.density ≤ form b.side ψ := by
  simpa only [one_mul, coupled, form] using
    foldy_lower_coupled (b := b) hd zero_le_one le_rfl h.1 h.2.1 h.2.2.1

end CoulombBEC
