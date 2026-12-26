module

public import CoulombBEC.CurrentShift

/-!
# Finite momentum cores and exact matrix entries of the point interaction
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N} {s : Finset (Config N)} {i j : Fin N}

def OnCore (s : Finset (Config N)) (f : Amp N) := ∀ x, x ∉ s → f x = 0

theorem OnCore.domain (h : OnCore s f) (ℓ : ℝ) : Domain ℓ f :=
  ⟨(hasSum_sum_of_ne_finset_zero (s := s) (f := fun x ↦ f x ^ 2)
    (fun x hx ↦ by simp [h x hx])).summable,
   (hasSum_sum_of_ne_finset_zero (s := s) (f := fun x ↦ free ℓ x * f x ^ 2)
    (fun x hx ↦ by simp [h x hx])).summable⟩

theorem OnCore.mass_eq (hf : OnCore s f) : mass f = ∑ x ∈ s, f x ^ 2 :=
  tsum_eq_sum fun x hx ↦ by simp [hf x hx]

theorem OnCore.kinetic_eq (hf : OnCore s f) (ℓ : ℝ) :
    kinetic ℓ f = ∑ x ∈ s, free ℓ x * f x ^ 2 :=
  tsum_eq_sum fun x hx ↦ by simp [hf x hx]

def spectator (i j : Fin N) (x : Config N) := x - transfer i j (x i)

theorem same_spectator (i j : Fin N) (x y : Config N) :
    spectator i j x = spectator i j y ↔ y = x + transfer i j (y i - x i) := by
  rw [sub_eq_add_neg,transfer_add,transfer_neg,spectator,spectator]
  constructor
  · intro h
    calc
      y = y - transfer i j (y i) + transfer i j (y i) := by abel
      _ = _ := by rw [← h]; abel
  · intro h
    calc
      _ = (x + (transfer i j (y i) + -transfer i j (x i))) - transfer i j (y i) := by abel
      _ = _ := congrArg (fun z ↦ z - transfer i j (y i)) h.symm

theorem transferred_iff (hij : i ≠ j) (x y : Config N) (p : Wave) :
    y = x + transfer i j p ↔ spectator i j x = spectator i j y ∧ p = y i - x i := by
  rw [same_spectator]
  constructor
  · intro he
    subst y
    simp [hij]
  · rintro ⟨he,rfl⟩
    exact he

def pairMatrix (s : Finset (Config N)) (v : Wave → ℝ) (i j : Fin N) (f g : Amp N) :=
  ∑ x ∈ s, ∑ y ∈ s, if spectator i j x = spectator i j y then
    v (y i - x i) * (f x * g y) else 0

theorem pair_matrix_sum (hf : OnCore s f) (hg : OnCore s g) (hij : i ≠ j) (v : Wave → ℝ) :
    HasSum (fun p ↦ v p * corr f g (transfer i j p)) (pairMatrix s v i j f g) := by
  let M (x y : Config N) (p : Wave) :=
    if y = x + transfer i j p then v p * (f x * g y) else 0
  have hxy (x y : Config N) : HasSum (M x y)
      (if spectator i j x = spectator i j y then v (y i - x i) * (f x * g y) else 0) := by
    by_cases he : spectator i j x = spectator i j y
    · simp only [M,transferred_iff hij,he,true_and,↓reduceIte]
      apply (hasSum_ite_eq (y i - x i) (v (y i - x i) * (f x * g y))).congr_fun
      intro p
      split <;> simp_all
    · simp [M,transferred_iff hij,he]
  refine (hasSum_sum (s := s) (fun x _ ↦ hasSum_sum (s := s)
    (fun y _ ↦ hxy x y))).congr_fun fun p ↦ ?_
  have hc : corr f g (transfer i j p) = ∑ x ∈ s, f x * g (x + transfer i j p) :=
    tsum_eq_sum fun x hx ↦ by simp [hf x hx]
  rw [hc,mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [M, sum_ite_eq']
  split
  · rfl
  · rename_i hn
    simp [hg _ hn]

theorem core_interaction (hf : OnCore s f) (hg : OnCore s g) (v : Wave → ℝ) :
    interaction v f g = (∑ i, ∑ j, if i = j then 0 else pairMatrix s v i j f g) /
      (4 * N : ℝ) := by
  have hh (i j : Fin N) : HasSum (fun p ↦ v p * (if i = j then 0 else
      corr f g (transfer i j p))) (if i = j then 0 else pairMatrix s v i j f g) := by
    by_cases hij : i = j
    · simp [hij]
    · simpa only [ite_eq_right hij] using pair_matrix_sum hf hg hij v
  simp only [interaction,pairs,mul_sum]
  rw [(hasSum_sum (s := univ) (fun i _ ↦ hasSum_sum (s := univ) (fun j _ ↦ hh i j))).tsum_eq]

end CoulombBEC
