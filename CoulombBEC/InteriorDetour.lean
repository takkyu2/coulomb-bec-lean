module

public import CoulombBEC.VerticalSheets

/-!
# A finite set of admissible detours with fixed first and last interior positions
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

def Suitable (m : ℕ) {n : ℕ} (H : ZMod n → ℕ) :=
  Roof.Lipschitz H ∧ H 0 = 0 ∧ H (↑(m-1)) = 0 ∧ ∀ i, H i < n/2

def Detour (n m : ℕ) :=
  {f : ZMod n → Fin (n/2) // Suitable m (fun i ↦ (f i).val)}

namespace Detour

variable {n m : ℕ}

instance [NeZero n] : Fintype (Detour n m) := by
  classical
  unfold Detour
  infer_instance

def level (d : Detour n m) (i : ZMod n) := (d.val i).val

theorem fits (d : Detour n m) : Suitable m d.level := d.property

theorem first (d : Detour n m) : d.level 0 = 0 := d.fits.2.1
theorem last (d : Detour n m) : d.level (↑(m-1)) = 0 := d.fits.2.2.1
theorem bound (d : Detour n m) (i) : d.level i < n/2 := d.fits.2.2.2 i

theorem inject : Function.Injective (level (n:=n) (m:=m)) :=
  fun _ _ he ↦ Subtype.ext (funext fun i ↦ Fin.ext (congrFun he i))

theorem exists_iff (H : ZMod n → ℕ) : (∃ d : Detour n m, d.level = H) ↔ Suitable m H := by
  constructor
  · rintro ⟨d,rfl⟩
    exact d.fits
  intro h
  exact ⟨⟨fun i ↦ ⟨H i,h.2.2.2 i⟩,h⟩,rfl⟩

def rise (d : Detour n m) (i : ℕ) :=
  if 1 ≤ i ∧ i ≤ m then d.level (↑(i-1)) else 0

theorem rise_entry (d : Detour n m) : d.rise 0 = 0 := by simp [rise]
theorem rise_exit (d : Detour n m) : d.rise (m+1) = 0 := by simp [rise]

theorem rise_at (d : Detour n m) (i : ℕ) (hi : i < m) :
    d.rise (i+1) = d.level (↑i) := by
  simp only [rise,ite_eq_left (show 1 ≤ i+1 ∧ i+1 ≤ m by omega),Nat.add_sub_cancel]

theorem rise_step (d : Detour n m) (i : ℕ) (hi : i ≤ m) :
    d.rise i ≤ d.rise (i+1)+1 ∧ d.rise (i+1) ≤ d.rise i+1 := by
  by_cases h : i = m
  · subst i
    simp only [rise,last]
    split_ifs <;> omega
  rw [rise_at _ _ (by omega)]
  cases i with
  | zero => simp [rise_entry,first]
  | succ i =>
    rw [rise_at _ _ (by omega),Nat.cast_succ]
    exact d.fits.1 _

def cell (d : Detour n m) (L : Lane n m) (i : ℕ) := L.lifted i (d.rise i)

theorem cell_entry (d : Detour n m) (L : Lane n m) : d.cell L 0 = L.entry := by
  rw [cell,rise_entry]; rfl

theorem cell_exit (d : Detour n m) (L : Lane n m) : d.cell L (m+1) = L.exitCell := by
  rw [cell,rise_exit]; rfl

theorem cell_axis (d : Detour n m) (L : Lane n m) (i : ℕ) :
    d.cell L i 0 = i := rfl

theorem cell_at [NeZero n] (d : Detour n m) (L : Lane n m) (i : Fin m) :
    d.cell L (i.val+1) = L.atNode (i.val,d.level (i.val:ZMod n)) := by
  have hn := L.size
  rw [cell,rise_at _ _ i.isLt]
  simp only [Lane.atNode,ZMod.val_natCast,Nat.mod_eq_of_lt (show i.val < n by omega)]

end Detour

end CoulombBEC
