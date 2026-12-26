module

public import CoulombBEC.SiteKernel
public import CoulombBEC.PairAlgebra

/-!
# Identification of the point-interaction graph in physical coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {U : Site → ℝ} {a : Wave → ℝ}
    {F G L : FieldFn b.N} {f g : Amp b.N} {E : ℝ}

theorem SiteKernel.matrix (hu : SiteKernel b U a) (hf : Regular b.side f)
    (ha : RealWave F f) (hb : RealWave G g) :
    wavePair G (potentialAct b U F) = (interaction a f g : ℂ) := by
  let T := fun i j ↦ pairAct i j (fun z ↦ (U z : ℂ)) F
  have ht (i : Fin b.N) (j) (hj : j ∈ univ.erase i) : MemLp (T i j) 2 volume :=
    hf.pair_lp b.side_pos (ne_of_mem_erase hj).symm ha hu.lp
  have hh (i : Fin b.N) (j) (hj : j ∈ univ.erase i) := ha.pair_against hb
    (ne_of_mem_erase hj).symm hu.lp (ht i j hj) (hu.absolute hf hb.square (ne_of_mem_erase hj).symm)
  have hm := hasSum_sum (s := univ) fun i _ ↦
    hasSum_sum (s := univ.erase i) fun j hj ↦ hh i j hj
  have h1 (i : Fin b.N) (_ : i ∈ univ) : MemLp (fun X ↦ ∑ j ∈ univ.erase i, T i j X)
      2 volume := memLp_finsetSum _ (ht i)
  have he : wavePair G (potentialAct b U F) = (((4*b.density)⁻¹:ℝ):ℂ) *
      ∑ i, ∑ j ∈ univ.erase i, wavePair G (T i j) := by
    rw [show potentialAct b U F = _ from funext (potentialAct_eq b U F),wavePair_smul,
      wavePair_sum hb.lp h1]
    exact congrArg _ (sum_congr rfl fun i _ ↦ wavePair_sum hb.lp (ht i))
  rw [he,← hm.tsum_eq]
  have hv := b.vol_pos
  have hn := b.num_pos
  have hv0 : (b.volume:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hn0 : ((b.N:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  rw [← tsum_mul_left,interaction,Complex.ofReal_div,Complex.ofReal_tsum,← tsum_div_const]
  refine tsum_congr fun q ↦ ?_
  rw [pairs_erase]
  simp only [hu.symbol,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_sum,← mul_sum,Box.density]
  field_simp

theorem Eigen.position_equation (h : Eigen b E f) (hu : SiteKernel b U (green b.side))
    (ha : RealWave F f) (hl : RealWave L (lap b.side f)) :
    ∀ᵐ X, L X + (pairPotential b U X:ℂ) * F X = (E:ℂ) * F X := by
  have hv := hu.act h.regular ha
  let B := fun X ↦ L X + potentialAct b U F X - (E:ℂ)*F X
  have hb : MemLp B 2 volume := (hl.lp.add hv).sub (ha.lp.const_mul _)
  have hz : B =ᵐ[volume] 0 := by
    apply wavePair_zero hb
    intro g G hg
    unfold B
    rw [wavePair_sub (F := fun X ↦ L X + potentialAct b U F X) hg.lp (hl.lp.add hv)
        (ha.lp.const_mul (E:ℂ)),wavePair_smul,
      wavePair_add hg.lp hl.lp hv,hu.matrix h.regular ha hg]
    have he := h.labelled_strong hg.square
    rw [shiftForm,grad_eq,dot_swap _ g,dot_swap f g] at he
    simp only [wavePair,hg.integral_dot hl,hg.integral_dot ha,
      ← Complex.ofReal_mul,← Complex.ofReal_add,← Complex.ofReal_sub,he,Complex.ofReal_zero]
  exact hz.mono fun X hx ↦ sub_eq_zero.mp hx

end CoulombBEC
