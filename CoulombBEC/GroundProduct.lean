module

public import CoulombBEC.StepAlgebra
public import CoulombBEC.FieldTwist

/-!
# Strong convergence on eigenstates, uniform over a finite time horizon
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {E s ε T : ℝ} {n : ℕ} {f : Amp b.N} {F G : FieldFn b.N}

theorem Ground.chain_error (h : Ground b f) (hf : RealWave F f) (hl : 1 < b.side/2)
    (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ {n G}, PointChain b (form b.side f) t n F G →
      waveSize (G-F) ≤ Real.exp (n*t)*(n*t*ε) := by
  filter_upwards [h.eigen.layer_error hf hl he,h.bottom.chain_bound hl zero_lt_one,
    self_mem_nhdsWithin] with t ht hb hp
  have ht' : 0 < t := hp
  intro n G hg
  have hk := hf.lp
  induction n generalizing G with
  | zero => cases hg; simp
  | succ n ih =>
    cases hg with
    | more h₁ h₂ =>
    have hi := ih h₁
    obtain ⟨A,ha⟩ := point_step_exists (b:=b) (form b.side f) ht'.le hk
    have hu := hb (.more (.zero _ (h₂.sub ha).left) (h₂.sub ha))
    simp only [zero_add,Nat.cast_one,mul_one,one_mul] at hu
    refine (waveSize_triangle (h₂.right hl ht'.le) (ha.right hl ht'.le) hk).trans
      ((add_le_add (hu.trans (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le))
        (ht A ha)).trans ?_)
    have hx := mul_le_mul_of_nonneg_right
      (Real.one_le_exp (show 0 ≤ (n+1:ℝ)*t by positivity)) (mul_nonneg ht'.le he.le)
    rw [← mul_assoc,← Real.exp_add,Nat.cast_add,Nat.cast_one,
      show t + n*t = (n+1:ℝ)*t by ring]
    linarith only [hx]

theorem Ground.product_limit (h : Ground b f) (hf : RealWave F f) (hl : 1 < b.side/2)
    (ht : 0 < T) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ {n G}, PointChain b (form b.side f) t n F G →
      n*t ≤ T → waveSize (G-F) ≤ ε := by
  let a := ε / (Real.exp T * T)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [h.chain_error hf hl ha,self_mem_nhdsWithin] with t hb hp n G hg hn
  have ht' : 0 < t := hp
  exact (hb hg).trans ((mul_le_mul (Real.exp_le_exp.mpr hn)
    (mul_le_mul_of_nonneg_right hn ha.le) (by positivity) (Real.exp_pos _).le).trans_eq (by
      unfold a; field_simp))

end CoulombBEC
