module

public import CoulombBEC.TallyCenter

/-!
# The volume-scaled second moment of a normalized spatial weight
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

def census (u : Site → ℝ) (X : Torus N) := 𝔼 i, u (site X i)
def scatter (u : Site → ℝ) (X : Torus N) := (census u X - 1)^2

theorem census_cont (hu : Continuous u) : Continuous (census (N:=N) u) := by
  unfold census
  simp only [expect_eq_sum_div_card]
  exact (continuous_finsetSum _ fun i _ ↦ hu.comp (continuous_site i)).div_const _

theorem scatter_cont (hu : Continuous u) : Continuous (scatter (N:=N) u) :=
  ((census_cont hu).sub continuous_const).pow 2

theorem square_eq (b : Box) (u : Site → ℝ) (X : Torus b.N) :
    ‖accumulated (centered u) X‖^2 = (b.N:ℝ)^2 * scatter u X := by
  have he : accumulated (centered u) X = (((b.N:ℝ) * (census u X - 1):ℝ):ℂ) := by
    rw [census,expect_eq_sum_div_card,card_univ,Fintype.card_fin,mul_sub,
      mul_div_cancel₀ _ b.num_pos.ne']
    simp [accumulated,centered,sum_sub_distrib]
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,scatter]

theorem variance_bound (h : Ground b ψ) (hf : RealWave F ψ) {K U : ℝ}
    (hw : Weight b.side u K U) :
    expect F (scatter u) ≤ (U / b.volume + K * chargeError b ψ) / b.density := by
  have hh := (second h hf (centered_cont hw.cont) hw.zero hw.center_band).trans
    (mul_le_mul_of_nonneg_left (add_le_add hw.l2 le_rfl) b.num_pos.le)
  have he : expect F (fun X ↦ ‖accumulated (centered u) X‖^2) =
      (b.N:ℝ)^2 * expect F (scatter u) := by
    simp only [expect,square_eq b u,mul_assoc,integral_const_mul]
  rw [he] at hh
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos b.num_pos)).mp
  apply hh.trans_eq
  have := b.num_pos
  have := b.vol_pos
  unfold Box.density
  field_simp

end Fluct

end CoulombBEC
