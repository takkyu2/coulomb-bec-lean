module

public import CoulombBEC.SmoothBonds

/-!
# The derivative of the actual long range potential with its canonical normalization
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R : ℝ} {i j : Fin N} {u : Wave → ℝ}
variable {b : Box}

theorem Rapid.bond_jet (h : Rapid ℓ u) (he : ∀ q, u (-q) = u q) (a : Axis N) :
    AxisJet ℓ a (twoBody (pairSeries u)) ((2:ℂ) • ∑ j ∈ univ.erase a.1,
      pairSeries (diffSymbol ℓ a.2 u) a.1 j) := by
  let w (i j : Fin N) := pairSeries (diffSymbol ℓ a.2 u) i j
  let g (e : Fin N × Fin N) := (pairSign e.1 e.2 a.1:ℂ) • w e.1 e.2
  have hg : ∑ e ∈ pairSet N, g e = (2:ℂ) • ∑ j ∈ univ.erase a.1, w a.1 j := by
    rw [pairSet_endpoints g a.1]
    have hz (e) (_ : e ∈ pairSet N) : (if a.1 ∈ spectators e.1 e.2 then g e else 0) = 0 := by
      split
      · simp [g,pairSign_zero ‹_›]
      rfl
    rw [sum_eq_zero hz,add_zero,smul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have ho (q) : diffSymbol ℓ a.2 u (-q) = -diffSymbol ℓ a.2 u q := by
      simp [diffSymbol,waveCoord_neg,he]
    have ht : w j a.1 = - w a.1 j := pairSeries_odd ho a.1 j
    have hn := (ne_of_mem_erase hj).symm
    simp only [g,ht,pairSign,ite_true,ite_eq_right hn,sub_zero,zero_sub,
      Complex.ofReal_one,Complex.ofReal_neg,one_smul,neg_one_smul,neg_neg]
    funext X
    exact (two_mul _).symm
  rw [← hg]
  exact AxisJet.sum fun e _ ↦ h.jet e.1 e.2 a

def farForce (b : Box) (R : ℝ) : VectorWave b.N := bondForce (↑(1 / (2*b.density)):ℂ) (smoothBond b.side R)

theorem far_formula (b : Box) (hr : 0 < R) :
    farPotential b R = (↑((4*b.density)⁻¹):ℂ) • twoBody (pairSeries (farSymbol b.side R)) := by
  funext X
  have he (z : Site) : (longKernel b.side R z:ℂ) = siteSeries (farSymbol b.side R) z :=
    congrFun (longKernel_series b.side_pos hr) z
  simp only [farPotential,pairPotential,Complex.ofReal_mul,Complex.ofReal_sum,he,
    Pi.smul_apply,smul_eq_mul,twoBody,pairSet_sum,Finset.sum_apply,pairSeries,Function.comp_apply]

theorem far_law (b : Box) (hr : 0 < R) : ForceLaw b R (farForce b R) := by
  refine ⟨?_,(smoothBond_valid b.side_pos hr).force_smooth _⟩
  intro a
  rw [far_formula b hr]
  have hh := ((far_rapid b.side_pos hr).bond_jet (far_even _ _) a).smul (↑((4*b.density)⁻¹):ℂ)
  rw [smul_smul,show (↑((4*b.density)⁻¹):ℂ) * 2 = ↑(1 / (2*b.density):ℝ) by push_cast; ring] at hh
  exact hh

end CoulombBEC
