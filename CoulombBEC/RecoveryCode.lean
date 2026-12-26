module

public import CoulombBEC.RecoverablePair

/-!
# A code with a fixed pair of geometric representatives, independent of terminal data
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Corridor

variable {b : Box} {n m : ℕ} [NeZero n] {g : Gate} {τ : ℝ}
    {j : PathGrid b τ} {Y : j.Point} {x : j.Tracks} {p : j.Path}
    {d f : Detour n m} {r : Rides n m} {U : Finset (Roof.Node n)}
    (C : Corridor g b n m)

open Roof

def encoder (n m : ℕ) : Pair n (Rides n m) where
  t := n/2
  alarm r s v := v.2 < levels r s v.1
  capped r s i v hv := by
    cases s
    · exact hv.trans (r.1.bound _)
    exact hv.trans (r.2.bound _)

omit [NeZero n] in
theorem encoder_top (r : Rides n m) : (encoder n m).top r = levels r := by
  funext s i
  have hh : Lipschitz (levels r s) := by
    cases s
    · exact r.1.fits.1
    exact r.2.fits.1
  have he := (encoder n m).capped r s
  exact le_antisymm (level_le he hh (fun _ hv ↦ (lt_irrefl _ hv).elim) _)
    (le_of_not_gt (safe he _))

def decode (C : Corridor g b n m) (U : Finset (Node n)) (z : Pair.Code U) : Rides n m :=
  letI : Nonempty (Rides n m) := ⟨C.still⟩
  Function.invFun ((encoder n m).sign U) z

theorem decode_sign (U : Finset (Node n)) (r : Rides n m) :
    (encoder n m).sign U (C.decode U ((encoder n m).sign U r)) =
      (encoder n m).sign U r := by
  let _ : Nonempty (Rides n m) := ⟨C.still⟩
  exact Function.invFun_eq ⟨r,rfl⟩

def Recorded (C : Corridor g b n m) (p : j.Path) (U : Finset (Node n)) :=
  (C.watch j).noted U p ∧ (C.watch j).Covers p (C.exceptional p) U

variable {C}

theorem Feasible.mark (h : C.Feasible Y x p r) (hu : C.Recorded p U) :
    (encoder n m).sign U r ∈ Pair.marks U := by
  obtain ⟨q,he,hh⟩ := h
  apply Pair.sign_bound
  intro i hi
  rw [Pair.high,encoder_top,← he]
  exact (max_le (hh.bound false _) (hh.bound true _)).trans (hu.1 i hi).1

theorem Feasible.unique (h : C.Feasible Y x p r) {w : Rides n m}
    (hw : C.Feasible Y x p w) (hu : C.Recorded p U)
    (hz : (encoder n m).sign U r = (encoder n m).sign U w) : r = w := by
  obtain ⟨q,he,hq⟩ := h
  obtain ⟨t,hf,ht⟩ := hw
  have hh : (C.test j Y).sign U q = (C.test j Y).sign U t := by
    simp only [Pair.sign,encoder_top] at hz
    simpa only [Pair.sign,he,hf] using hz
  exact levels_injective (he.symm.trans ((hq.unique ht hu.2 hh).trans hf))

end Corridor

end CoulombBEC
