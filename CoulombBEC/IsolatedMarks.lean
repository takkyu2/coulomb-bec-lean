module

public import CoulombBEC.PocketMass
public import CoulombBEC.ApartSites

/-!
# Marking particles at separated sites with bounded total weight
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {Q : Type} [Fintype Q] {b : Box} {z : Q → Site} {ℓ : ℝ} {N : ℕ}
    {i : Fin N} {x : Site} {q r : Q}

def markedPockets (b : Box) (z : Q → Site) (i : Fin b.N) (X : Torus b.N) :=
  ∑ q, pocketMark b (z q) i X

def pocketGate (b : Box) (z : Site) (i : Fin b.N) := sampleBump b.side (1/4) i z

theorem pocketGate_smooth (hl : 1 < b.side/2) (z : Site) (i : Fin b.N) :
    BoxSmooth b.side (pocketGate b z i) :=
  sampleBump_smooth b.side_pos (by norm_num) (by linarith) _ _

theorem pocketGate_off {z : Site} {X : Torus b.N} {i : Fin b.N}
    (hx : ¬ AtPocket b.side (site X i) z) : pocketGate b z i X = 0 :=
  pocket_bump_off (by norm_num) le_rfl hx

theorem pocketMark_off {z : Site} {X : Torus b.N} {i : Fin b.N}
    (hx : ¬ AtPocket b.side (site X i) z) : pocketMark b z i X = 0 := by
  rw [pocketMark,rayCoord,pocketVec,pocket_bump_off (by norm_num) (by norm_num) hx,
    zero_mul,mul_zero]

theorem gate_inside {z : Site} {X : Torus b.N} {i : Fin b.N}
    (hm : pocketMark b z i X ≠ 0) : pocketGate b z i X = 1 := by
  have hx : siteRadius b.side (site X i-z) < 1/8 := by
    by_contra! hh
    exact hm (by rw [pocketMark,rayCoord,pocketVec,sampleBump,ballBump,cut_zero
      (by norm_num) hh,zero_mul,mul_zero])
  exact cut_one (by norm_num) (radius_nn b.side_pos _) (by linarith)

theorem markedPockets_smooth (hl : 1 < b.side/2) (hd : 1 ≤ b.density)
    (z : Q → Site) (i : Fin b.N) : BoxSmooth b.side (markedPockets b z i) :=
  BoxSmooth.finSum (s:=univ) (fun q _ ↦ pocketMark_smooth hl hd (z q) i)

namespace ApartSites
variable (h : ApartSites b.side z)
include h

theorem marks_half (i : Fin b.N) (X : Torus b.N) :
    markedPockets b z i X^2 ≤ 1/2 := by
  by_cases he : ∃ q, AtPocket b.side (site X i) (z q)
  · obtain ⟨q,hq⟩ := he
    rw [markedPockets,h.take b.side_pos hq (fun _ hr ↦ pocketMark_off hr)]
    exact pocketMark_half ..
  push Not at he
  simp [markedPockets,fun q ↦ pocketMark_off (he q)]

theorem marks_gate (q : Q) (i : Fin b.N) (X : Torus b.N) :
    markedPockets b z i X^2 * pocketGate b (z q) i X = pocketMark b (z q) i X^2 := by
  by_cases hq : AtPocket b.side (site X i) (z q)
  · rw [markedPockets,h.take b.side_pos hq (fun _ hr ↦ pocketMark_off hr)]
    by_cases hm : pocketMark b (z q) i X = 0
    · simp [hm]
    rw [gate_inside hm,mul_one]
  simp [pocketGate_off hq,pocketMark_off hq]

theorem marks_sum (X : Torus b.N) :
    ∑ i, markedPockets b z i X^2 ≤ b.density * Fintype.card Q := by
  have he (i : Fin b.N) : markedPockets b z i X^2 = ∑ q, pocketMark b (z q) i X^2 :=
    h.squares b.side_pos (x:=site X i) fun _ hr ↦ pocketMark_off hr
  simp only [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _q : Q, b.density := sum_le_sum fun q _ ↦ by
      rw [pocketMark_sum]; linarith only [pocketMass_le (z q) X,b.density_pos]
    _ = _ := by simp [mul_comm]

theorem marks_cost (hl : 1 < b.side/2) (hd : 1 ≤ b.density) (X : Torus b.N) :
    ∑ i, realDir b.side (markedPockets b z i) X ≤
      ∑ q, ∑ i, realDir b.side (sampleBump b.side (1/8) i (z q)) X := by
  have he (i : Fin b.N) : realDir b.side (markedPockets b z i) X =
      ∑ q, realDir b.side (pocketMark b (z q) i) X :=
    h.cost b.side_pos (i:=i) (fun q ↦ pocketMark_smooth hl hd (z q) i)
      (fun _ _ hr ↦ pocketMark_off hr) X
  simp only [he]
  rw [sum_comm]
  exact sum_le_sum fun q _ ↦ pocketMark_cost hl hd (z q) X

end ApartSites

end CoulombBEC
