module

public import CoulombBEC.CommonWindow
public import CoulombBEC.LiftedWindow
public import CoulombBEC.WindowStability
public import CoulombBEC.WindowLimit

/-!
# From a common discrete test to the true canonical wave on the torus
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

open Sway

variable {k n m : ℕ} [NeZero n] {g : Gate} {R K : ℝ} {a : Sway.Square k → Cell n}

variable {τ E δ : ℝ} {j : PathGrid b τ}

variable {η W : ℝ} {u : j.Vertex → ℝ}

theorem transfer_grid (h : j.Valid E) (hu : ∀ x,0 ≤ u x) (s : j.Vertex) :
    windowTransfer (law u) (meshLift (j.arrival E)) (meshSite s) =
      b.N * Turn.gap u (fun x ↦ u (x-s)) (j.arrival E) := by
  rw [windowTransfer,← Turn.cone_gap h.landing_shift,expect_eq_sum_div_card,
    card_univ,Fintype.card_fin,mul_div_cancel₀ _ b.num_pos.ne']
  refine sum_congr rfl fun i _ ↦ ?_
  rw [law_change hu,← waveSize_sq,meshLift_size,rms_sq]

def expense := 2*loss+8

theorem expense_pos : 0 < expense := by
  have := loss_pos
  unfold expense
  positivity

omit [NeZero n] in
theorem Complete.cost (h : Complete j E η W F n u) (hf : MemLp F 2 volume)
    (i : Fin 3) (r : ℕ) (hr : r ≤ n/24) :
    windowTransfer (law u) F (slabOffset n i r) ≤ b.volume * (expense*η) := by
  let _ : IsProbabilityMeasure (law u) := law_prob h.nn h.mass
  obtain ⟨s,hs,he⟩ := h.all i r hr
  rw [← hs]
  refine (window_stable hf (meshLift_lp (j.arrival E)) _ _).trans ?_
  rw [transfer_grid h.valid h.nn]
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he b.num_pos.le)
    zero_le_two) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.close (by norm_num))
      b.num_pos.le)).trans_eq ?_
  rw [b.number,expense]
  have := b.density_pos
  field_simp

omit [NeZero n] in
theorem Complete.test (h : Complete j E η W F n u) (hn : 96 ≤ n) (hw : b.side ≤ W*n)
    (hg : Ground b ψ) (hf : RealWave F ψ) :
    WindowTest b W (expense*η) :=
  ⟨n,law u,ψ,F,hn,hw,law_prob h.nn h.mass,law_support h.support,hg,hf,h.cost hf.lp⟩

end Fluct

end CoulombBEC
