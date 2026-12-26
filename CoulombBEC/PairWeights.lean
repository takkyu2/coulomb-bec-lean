module

public import CoulombBEC.BandWeights
public import CoulombBEC.PhaseWeights

/-!
# Size and exact absence of spectator derivatives before applying the mask
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {x : ScalePoint N} {i j : Fin N} {n : ℕ} {C D : ℝ}
    {𝕂 : Type} [RCLike 𝕂] {U V : Torus N → 𝕂}

structure PairWeights (x : ScalePoint N) (i j : Fin N) (n : ℕ) (U : Torus N → 𝕂) (C : ℝ) : Prop where
  smooth : BoxSmooth x.side U
  size : x.size n U ≤ C
  mark : ∀ b : Axis N, b.1 ≠ i → b.1 ≠ j → x.mark b n U = 0

namespace PairWeights

theorem nn (h : PairWeights x i j n U C) : 0 ≤ C := (x.size_nn _ _).trans h.size

theorem relax (h : PairWeights x i j n U C) (he : C ≤ D) : PairWeights x i j n U D :=
  ⟨h.smooth,h.size.trans he,h.mark⟩

theorem mul (h : PairWeights x i j n U C) (g : PairWeights x i j n V D) :
    PairWeights x i j n (U*V) (2^n*(C*D)) := by
  refine ⟨h.smooth.mul g.smooth,(x.size_mul h.smooth g.smooth n).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul h.size g.size (x.size_nn _ _) h.nn)
      (by positivity)),fun b hi hj ↦ ?_⟩
  have he := x.mark_mul h.smooth g.smooth b n
  rw [h.mark b hi hj,g.mark b hi hj,zero_mul,mul_zero,zero_add,mul_zero] at he
  exact le_antisymm he (x.mark_nn _ _ _)

theorem add (h : PairWeights x i j n U C) (g : PairWeights x i j n V D) :
    PairWeights x i j n (U+V) (C+D) := by
  refine ⟨h.smooth.add g.smooth,(x.size_add h.smooth g.smooth n).trans
    (add_le_add h.size g.size),fun b hi hj ↦ ?_⟩
  have he := x.mark_add h.smooth g.smooth b n
  rw [h.mark b hi hj,g.mark b hi hj,zero_add] at he
  exact le_antisymm he (x.mark_nn _ _ _)

theorem scale (h : PairWeights x i j n U C) (z : 𝕂) :
    PairWeights x i j n (z • U) (‖z‖*C) := by
  refine ⟨h.smooth.scale _,?_,fun b hi hj ↦ ?_⟩
  · rw [(x.weights_scale h.smooth _ _).1]
    exact mul_le_mul_of_nonneg_left h.size (norm_nonneg _)
  rw [(x.weights_scale h.smooth _ _).2,h.mark b hi hj,mul_zero]

theorem cplx {u : Torus N → ℝ} (h : PairWeights x i j n u C) :
    PairWeights x i j n (complexifyField u) C := by
  refine ⟨h.smooth.cplx,?_,fun b hi hj ↦ ?_⟩
  · rw [(x.weights_complex h.smooth _).1]
    exact h.size
  rw [(x.weights_complex h.smooth _).2,h.mark b hi hj]

theorem green {R ε : ℝ} (hc : CutBand x.side R ε) (hr : x.r = sep x.side i j x.pos) (n : ℕ) :
    PairWeights x i j n (bandGreen x.side R ε i j) (bandBudget n / x.r) :=
  ⟨hc.smooth _ _,x.band_size hc hr n,fun b hi hj ↦ x.band_mark hc i j b hi hj n⟩

theorem coord (hr : x.r = sep x.side i j x.pos) (hx : x.r < x.side/8) (a : Three) (n : ℕ) :
    PairWeights x i j n (pairCoord x.side i j a) (coordinateBudget n * x.r) :=
  ⟨pairCoord_smooth x.hl _ _ _,x.coord_size hr hx a n,fun b hi hj ↦ x.coord_mark i j a b hi hj n⟩

theorem argument (hr : x.r = sep x.side i j x.pos) (hx : x.r < x.side/8)
    (p : Wave) (n : ℕ) : PairWeights x i j n (pairArgument x.side p i j)
      (3*coordinateBudget n*x.r*radius x.side p) :=
  ⟨pairArgument_smooth x.hl _ _ _,x.argument_size hr hx p n,
    fun b hi hj ↦ x.argument_mark p i j b hi hj n⟩

theorem phase {p : Wave} (hu : x.r * radius x.side p ≤ 1) (i j : Fin N) (n : ℕ) :
    PairWeights x i j n (character (kick i p)) ((3:ℝ)^n) :=
  ⟨BoxSmooth.phase _ _,x.phase_size hu i n,fun b hi _ ↦ x.phase_mark p i b hi n⟩

end PairWeights

end CoulombBEC
