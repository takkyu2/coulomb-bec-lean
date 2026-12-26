module

public import CoulombBEC.GridFit

/-!
# Sampling the fit with an orbit chosen at each displacement separately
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

variable {m : ℕ+} {p : Vec b} {δ C ε : ℝ}

theorem choose_fit (hc : Control b p δ C) (g : Sites b.N m → ℝ) (r : Cell m.val)
    (he : len b (residue b (meshLift g) (meshSite r) p)^2 < ε) :
    ∃ a, Turn.Profile g r a δ (C / b.density) (ε / b.density) := by
  let w := residue b (meshLift g) (meshSite r) p
  have hv := hc.residue (meshLift_lp g) (meshSite r)
  have ht (i : Fin b.N) : Integrable (fun Z ↦ ‖w i Z‖^2) := normSq_int (hv i)
  have hh : (∫ Z, ∑ i, ‖w i Z‖^2) < ε * b.volume := by
    rw [integral_finsetSum _ (fun i _ ↦ ht i)]
    rw [len_sq,div_lt_iff₀ b.vol_pos] at he
    exact he
  obtain ⟨X,hx,hg⟩ := orbit_pick m (integrable_finsetSum _ (fun i _ ↦ ht i)) hh
  refine ⟨select b m p X,?_,?_,?_,?_⟩
  · intro Y x i
    simp only [select,point_common,← add_assoc,hc.flat]
  · intro Y i
    rw [select,abs_neg]
    exact (Complex.abs_re_le_norm _).trans (hc.size i _)
  · intro Y i q h
    simp only [select,point_change,← add_assoc,neg_sub_neg,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hc.second i q.1 h _ _)
  exact (sample_miss p X hx g r).trans ((div_le_div_of_nonneg_right hg.le b.num_pos.le).trans_eq
    (by rw [Box.density,div_div_eq_mul_div]))

end Walk

end CoulombBEC
