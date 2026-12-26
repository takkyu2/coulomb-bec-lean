module

public import CoulombBEC.ShellAction
public import CoulombBEC.SmoothChange

/-!
# Restriction of both plane contractions to the kicked label
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}

def phasedProj (ℓ R ε : ℝ) (p : Wave) {N : ℕ} (i j : Fin N) :=
  (character (kick i p) : FieldFn N) * forceProj ℓ R ε p i j

theorem shell_kick (b : Box) (R ε : ℝ) (p : Wave) (i : Fin b.N) :
    ∑ a, (component b.side (kick i p) a:ℂ) •
      ((character (kick i p) : FieldFn b.N) * shortForce b R ε a) =
        (pairFactor b:ℂ) • ∑ j ∈ univ.erase i, phasedProj b.side R ε p i j := by
  rw [Fintype.sum_prod_type,sum_eq_single i]
  · funext X
    simp only [kick_coord,ite_true,shortForce,phasedProj,forceProj,Finset.sum_apply,
      Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  · intro j _ hj
    simp [kick_coord,hj]
  simp

theorem plane_short (b : Box) (R ε : ℝ) (p : Wave) :
    planeScalar b.side p (shortForce b R ε) =
      (-2*(pairFactor b:ℂ)) • twoBody (phasedProj b.side R ε p) := by
  simp only [planeScalar,shell_kick,← smul_sum,smul_smul,twoBody,pairSet_sum]

theorem vector_short (b : Box) (R ε : ℝ) (p : Wave) (a : Axis b.N) :
    planeVector b.side p (shortForce b R ε) a =
      (waveCoord b.side p a.2:ℂ) • (pairFactor b:ℂ) •
        ∑ j ∈ univ.erase a.1, phasedProj b.side R ε p a.1 j := by
  rw [planeVector,sum_eq_single a.1]
  · rw [← shell_kick]
    simp only [kick_coord b.side a.1 p a,ite_true,smul_sum,smul_smul]
  · intro j _ hj
    simp [kick_coord b.side j p a,Ne.symm hj]
  simp

namespace CutBand
variable (h : CutBand b.side R ε)
include h

theorem phased_smooth (p : Wave) (i j : Fin b.N) :
    BoxSmooth b.side (phasedProj b.side R ε p i j) :=
  (BoxSmooth.phase _ _).mul (h.proj_smooth p i j)

theorem plane_short_smooth (p : Wave) :
    BoxSmooth b.side (planeScalar b.side p (shortForce b R ε)) := by
  rw [plane_short]
  exact (twoBody_smooth (h.phased_smooth p)).scale _

theorem phased_p (p : Wave) (hn : i ≠ j) (a : Axis b.N) :
    pD b.side a (phasedProj b.side R ε p i j) =
      ((if a.1=i then waveCoord b.side p a.2 else 0 : ℝ):ℂ) • phasedProj b.side R ε p i j +
      (character (kick i p) : FieldFn b.N) *
        ((pairSign i j a.1:ℂ) • pD b.side (i,a.2) (forceProj b.side R ε p i j)) := by
  rw [phasedProj,(BoxSmooth.phase _ _).p_mul (h.proj_smooth p i j) b.side_pos,phase_pD,
    kick_coord,(proj_pair _ _ _ _ _ _).sign hn b.side a,smul_mul_assoc]

end CutBand

end CoulombBEC
