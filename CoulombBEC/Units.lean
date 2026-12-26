module

public import CoulombBEC.Profile

/-!
# Conversion between physical, plasma and atomic units
-/

@[expose] public section
noncomputable section
open Real

namespace CoulombBEC

namespace Box

theorem vol_pos (b : Box) : 0 < b.volume := pow_pos b.side_pos _

theorem one_le_volume (b : Box) (h : 1 ≤ b.side) : 1 ≤ b.volume := one_le_pow₀ h

theorem num_pos (b : Box) : 0 < (b.N : ℝ) := by exact_mod_cast b.particles

theorem density_pos (b : Box) : 0 < b.density := div_pos b.num_pos b.vol_pos

theorem number (b : Box) : (b.N : ℝ) = b.density * b.volume :=
  (div_mul_cancel₀ _ b.vol_pos.ne').symm

/-- A family in which density and side can grow independently. -/
def integerBox (d L : ℕ) : Box where
  N := (d + 1) * (L + 1) ^ 3
  side := (L : ℝ) + 1
  particles := by positivity
  side_pos := by positivity

theorem integerBox_density (d L : ℕ) : (integerBox d L).density = d + (1 : ℝ) := by
  simp only [density, volume, integerBox, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
  field_simp

end Box

/-- The zero-background-subtracted Green function scales as inverse length.
The two algebraic identities agree with the kinetic energy unit k². -/
theorem plasma_scaling {N : ℕ} {L g ρ k : ℝ} (hL : 0 < L) (hg : 0 < g)
    (hρ : ρ = N / L ^ 3) (hk : 0 < k) (hpl : k ^ 4 = 8 * π * g * ρ) :
    (N : ℝ) / (k * L) ^ 3 = k / (8 * π * g) ∧
    (4 * π * g * k) / k ^ 2 = 1 / (2 * ((N : ℝ) / (k * L) ^ 3)) := by
  have heq : (N : ℝ) / (k * L) ^ 3 = k / (8 * π * g) := by
    rw [hρ] at hpl
    field_simp at hpl ⊢
    nlinarith
  exact ⟨heq, by rw [heq]; field_simp; norm_num⟩

theorem atomicScale_pos : 0 < atomicScale := by unfold atomicScale; positivity

private theorem rpow_three_quarters {x : ℝ} (hx : 0 < x) :
    (x ^ (3 / 4 : ℝ)) ^ 4 = x ^ 3 := by
  rw [← Real.rpow_mul_natCast hx.le, show (3 / 4 : ℝ) * (↑(4 : ℕ) : ℝ) = (↑(3 : ℕ) : ℝ)
    by norm_num, Real.rpow_natCast]

theorem atomic_conversion {d ρ rs k : ℝ} (hk : 0 < k) (hrs : 0 < rs)
    (hd : d = k / (16 * π)) (hpl : k ^ 4 = 16 * π * ρ) (hr : 4 * π * ρ * rs ^ 3 = 3) :
    depletionConstant / d = atomicScale * depletionConstant * rs ^ (3 / 4 : ℝ) := by
  have ha : atomicScale ^ 4 = (16 * π) ^ 3 * (4 * π / 3) := by
    rw [atomicScale, mul_pow, rpow_three_quarters (by positivity),
      ← Real.rpow_mul_natCast (by positivity : 0 ≤ 4 * π / 3),
      show (1 / 4 : ℝ) * (↑(4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hc : 1 / d = atomicScale * rs ^ (3 / 4 : ℝ) := by
    have hp := atomicScale_pos
    rw [hd]
    apply (pow_left_strictMonoOn₀ (show 4 ≠ 0 by decide)).injOn
    · exact Set.mem_Ici.mpr (by positivity)
    · exact Set.mem_Ici.mpr (by positivity)
    dsimp only
    rw [mul_pow, ha, rpow_three_quarters hrs, div_pow, div_pow, hpl]
    have hρ : 0 < ρ := pos_of_mul_pos_left
      (show 0 < ρ * (4 * π * rs ^ 3) by nlinarith) (by positivity)
    field_simp
    nlinarith
  rw [div_eq_mul_one_div, hc]
  ring

end CoulombBEC
