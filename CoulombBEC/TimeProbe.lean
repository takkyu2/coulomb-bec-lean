module

public import CoulombBEC.ProbeChange
public import CoulombBEC.LocalNet

/-!
# Selecting the largest of a finite set of local fluctuations at each center
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Q : Type} [Fintype Q] {b : Box} {t : Finset Space} {A : ℝ}

def probeChange (b : Box) (t : Finset Space) (z : Site) (X Y : Torus b.N) :=
  ∑ v ∈ t, |fieldIncrement b z v X - fieldIncrement b z v Y|

theorem probeChange_nn (z : Site) (X Y : Torus b.N) :
    0 ≤ probeChange b t z X Y := sum_nonneg fun _ _ ↦ abs_nonneg _

theorem probeChange_le (z : Site) (X Y : Torus b.N) {v : Space} (hv : v ∈ t) :
    |fieldIncrement b z v X - fieldIncrement b z v Y| ≤ probeChange b t z X Y :=
  single_le_sum (f:=fun w ↦ |fieldIncrement b z w X - fieldIncrement b z w Y|)
    (fun _ _ ↦ abs_nonneg _) hv

def probeSign (A : ℝ) (i : Bool) := if i then A else -A

theorem probeSign_size (ha : 0 ≤ A) (i : Bool) : |probeSign A i| ≤ A := by
  cases i <;> simp [probeSign,abs_of_nonneg ha]

theorem choose_timeProbe (hn : ProbeNet t) (ha : 0 ≤ A) (z : Site) (X Y : Torus b.N) :
    ∃ w : t × Bool, A * probeChange b t z X Y ≤
      probeSign (A*t.card) w.2 *
        (fieldIncrement b z w.1 X - fieldIncrement b z w.1 Y) := by
  obtain ⟨u,hu,_⟩ := hn.dense 0 (by simp)
  let f := fun v ↦ fieldIncrement b z v X - fieldIncrement b z v Y
  obtain ⟨v,hv,hm⟩ := exists_max_image t (fun v ↦ |f v|) ⟨u,hu⟩
  have hh : probeChange b t z X Y ≤ t.card * |f v| := by
    refine (sum_le_sum hm).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
  have hh' := mul_le_mul_of_nonneg_left hh ha
  rw [← mul_assoc] at hh'
  by_cases he : 0 ≤ f v
  · refine ⟨(⟨v,hv⟩,true),?_⟩
    rw [abs_of_nonneg he] at hh'
    exact hh'
  · refine ⟨(⟨v,hv⟩,false),?_⟩
    rw [abs_of_neg (lt_of_not_ge he),mul_neg,← neg_mul] at hh'
    exact hh'

def choiceTilt (b : Box) (z : Q → Site) (A : ℝ) (w : Q → t × Bool) :=
  driftTest b z (fun q ↦ ((w q).1:Space)) (fun q ↦ probeSign (A*t.card) (w q).2)

open Classical in
theorem choice_change (hn : ProbeNet t) (ha : 0 ≤ A) (z : Q → Site)
    (X Y : Torus b.N) :
    exp (A * ∑ q, probeChange b t (z q) X Y) ≤
      ∑ w : Q → t × Bool, exp (choiceTilt b z A w X - choiceTilt b z A w Y) := by
  classical
  choose w hw using fun q ↦ choose_timeProbe hn ha (z q) X Y
  refine le_trans ?_ (single_le_sum (f:=fun w : Q → t × Bool ↦
    exp (choiceTilt b z A w X - choiceTilt b z A w Y)) (fun _ _ ↦ (exp_pos _).le)
    (mem_univ w))
  apply exp_le_exp.mpr
  simp only [choiceTilt,driftTest,linearProbe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,
    ← sum_sub_distrib,← mul_sub]
  exact sum_le_sum fun q _ ↦ hw q

end CoulombBEC
