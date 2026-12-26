module

public import CoulombBEC.AverageUpdate

/-!
# Replacing selected coordinates of a finite configuration
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I A : Type} [DecidableEq I] {s t : Finset I} {x y : I → A}

def patch (s : Finset I) (x y : I → A) (i : I) := if i ∈ s then y i else x i

@[simp] theorem patch_in {i : I} (h : i ∈ s) (x y : I → A) :
    patch s x y i = y i := ite_eq_left h

@[simp] theorem patch_out {i : I} (h : i ∉ s) (x y : I → A) :
    patch s x y i = x i := ite_eq_right h

@[simp] theorem patch_self (s : Finset I) (x : I → A) : patch s x x = x := by
  ext i
  simp [patch]

theorem patch_absorb (hs : t ⊆ s) (x y z : I → A) :
    patch s (patch t x y) z = patch s x z := by
  funext i
  by_cases hi : i ∈ s
  · rw [patch_in hi,patch_in hi]
  simp [patch,hi,mt (@hs i) hi]

theorem patch_union (s t : Finset I) (x y : I → A) :
    patch (s ∪ t) x y = patch s (patch t x y) y := by
  funext i
  by_cases hi : i ∈ s <;> simp [patch,hi]

theorem patch_push (hs : t ⊆ s) (x y z : I → A) :
    patch t (patch s x y) z = patch s x (patch t y z) := by
  funext i
  by_cases hi : i ∈ t
  · simp [patch,hi,hs hi]
  simp [patch,hi]

def patchSwap (s : Finset I) (p : (I → A) × (I → A)) :=
  (patch s p.1 p.2,patch s p.2 p.1)

theorem patchSwap_inv (s : Finset I) : Function.Involutive (patchSwap (A:=A) s) := by
  rintro ⟨x,y⟩
  ext i <;> by_cases hi : i ∈ s <;> simp [patchSwap,patch,hi]

def Uses (s : Finset I) (f : (I → A) → ℝ) :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

variable {f g : (I → A) → ℝ}

omit [DecidableEq I] in
theorem Uses.mono (h : Uses s f) (hs : s ⊆ t) : Uses t f :=
  fun x y he ↦ h x y fun i hi ↦ he i (hs hi)

theorem Uses.merge (h : Uses s f) (k : Uses t g) : Uses (s ∪ t) (fun z ↦ f z * g z) := by
  intro x y he
  dsimp only
  rw [h x y (fun i hi ↦ he _ (mem_union_left _ hi)), k x y (fun i hi ↦ he _ (mem_union_right _ hi))]

theorem Uses.read (h : Uses s f) (x y : I → A) : f (patch s x y) = f y :=
  h _ _ fun _ hi ↦ patch_in hi _ _

theorem Uses.keep (h : Uses s f) (hd : Disjoint s t) (x y : I → A) :
    f (patch t x y) = f x := h _ _ fun _ hi ↦ patch_out (Finset.disjoint_left.mp hd hi) _ _

theorem Uses.update (h : Uses s f) {i : I} (hi : i ∉ s) (x : I → A) (v : A) :
    f (Function.update x i v) = f x :=
  h _ _ fun k hk ↦ Function.update_of_ne (show k ≠ i by rintro rfl; contradiction) _ _

variable [Fintype I] [Fintype A]

theorem avg_patch_swap (s : Finset I) (G : (I → A) → (I → A) → ℝ) :
    (𝔼 x, 𝔼 y, G x y) = 𝔼 x, 𝔼 y, G (patch s x y) (patch s y x) := by
  let e := (patchSwap_inv (A:=A) s).toPerm
  have h := Fintype.expect_equiv e (fun p ↦ G (patch s p.1 p.2) (patch s p.2 p.1))
    (fun p ↦ G p.1 p.2) (fun _ ↦ rfl)
  rw [avg_pair,avg_pair] at h
  exact h.symm

def redraw (s : Finset I) (f : (I → A) → ℝ) (x : I → A) := 𝔼 y, f (patch s x y)

variable [Nonempty A]

theorem avg_redraw (s : Finset I) (f : (I → A) → ℝ) :
    (𝔼 x, f x) = 𝔼 x, redraw s f x := by
  simpa [redraw] using avg_patch_swap s (fun x (_ : I → A) ↦ f x)

theorem Uses.independent (hf : Uses s f) (hg : Uses t g) (hd : Disjoint s t) :
    (𝔼 x, f x * g x) = (𝔼 x, f x) * (𝔼 x, g x) := by
  rw [avg_redraw t]
  simp only [redraw,hg.read,hf.keep hd,← mul_expect,← expect_mul]

end CoulombBEC
