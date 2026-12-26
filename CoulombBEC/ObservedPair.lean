module

public import CoulombBEC.PhysicalPair

/-!
# The actual measured probes and path counts make all four layouts admissible
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

def Gate.pairLevel (g : Gate) := max g.limit (2*Curve.tubeSum g.tube)

namespace PathGrid.Crossing

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {n m : ℕ} [NeZero n] [NeZero m]
  {g : Gate} {Y : j.Point} {l : Fin b.N → ℕ} {x y : j.Tracks}
  (C D : j.Crossing g Y n m) (d f : Detour n m)

variable {r : (C.seats d).Pick} {s : (D.seats f).Pick}
  (h : (C.seats d).Ranked r l) (k : (D.seats f).Ranked s l)

theorem checked {z : Site} (he : g.Eligible j Y z) :
    j.Checked g.t (C.duo D d f h k).labels Y z g.pairLevel := by
  have hd := Curve.tubeSum_ge g.tube_large
  refine ⟨le_trans (show 0 ≤ 2*Curve.tubeSum g.tube by positivity) (le_max_right _ _),
    fun v hv ↦ (he.probes _ hv).trans (le_max_left _ _),?_⟩
  exact (samples_count (C.labeled d h).home (D.labeled f k).home _).trans (le_max_right _ _)

theorem regulated (hx : C.lane.chosen g j Y d x) (hy : D.lane.chosen g j Y f y) :
    (C.duo D d f h k).Regulated g.t g.pairLevel := by
  refine ⟨?_,C.checked D d f h k hx.1.start,C.checked D d f h k hy.1.start⟩
  intro i hi
  apply C.checked D d f h k
  rcases C.centered D d f h k i hi with ⟨ha,he⟩|⟨ha,he⟩
  · rw [he]
    exact C.eligible d h hx i ha
  rw [he]
  rcases Seats.cases_label ha with rfl|⟨v,rfl⟩
  · rw [k.tag,D.finish_eq]
    exact hy.1.finish
  rw [k.chosen]
  exact (hy.interior v).toEligible

end PathGrid.Crossing

namespace Curve

variable {b : Box} {D : ℝ} {m : ℕ} (P Q : Curve b D m)

def band (R : ℝ) := univ.filter fun i : Fin m ↦ P.sep Q (i.val+1) ≤ R

theorem mem_band {i : Fin m} {R : ℝ} :
    i ∈ P.band Q R ↔ P.sep Q (i.val+1) ≤ R := by simp [band]

theorem band_flip (R : ℝ) : P.band Q R = Q.band P R := by rw [band,band,P.sep_flip]

theorem band_mono {R R' : ℝ} (he : R ≤ R') : P.band Q R ⊆ P.band Q R' :=
  fun _ hi ↦ (P.mem_band Q).mpr (((P.mem_band Q).mp hi).trans he)

theorem count_band (R : ℝ) :
    ((P.band Q R).card:ℝ) ≤ (1+R)^2 * P.score Q := by
  have he := P.score_cover Q (s:=P.band Q R) (l:=fun i ↦ i.val+1)
    (fun i _ k _ h ↦ Fin.ext (Nat.add_right_cancel h)) (fun i _ ↦ by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [mul_sum]
  have hh (i) (hi : i ∈ P.band Q R) :
      1 ≤ (1+R)^2 * decay 2 (P.sep Q (i.val+1)) := by
    have hn := P.sep_nn Q (i.val+1)
    rw [decay,← mul_div_assoc,mul_one,one_le_div (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by have := (P.mem_band Q).mp hi; linarith) _
  simpa using sum_le_sum hh

end Curve

end CoulombBEC
