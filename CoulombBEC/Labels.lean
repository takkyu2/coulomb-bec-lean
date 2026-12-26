module

public import CoulombBEC.Occupation

/-!
# Single-particle and pair counts on the labelled configuration space
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {x y : Config N} {p q k : Wave} {i j : Fin N}

def occNat (k : Wave) (x : Config N) : ℕ := ∑ i, if x i = k then 1 else 0

@[simp] theorem cast_occNat (k : Wave) (x : Config N) : (occNat k x : ℝ) = countMode k x := by
  simp [occNat, countMode]

theorem occNat_le (k : Wave) (x : Config N) : occNat k x ≤ N := by
  exact_mod_cast (show (occNat k x : ℝ) ≤ N by rw [cast_occNat]; exact countMode_le x k)

theorem occNat_pos (x : Config N) (i : Fin N) : 0 < occNat (x i) x := by
  apply lt_of_lt_of_le _ (single_le_sum
    (f := fun j ↦ if x j = x i then (1 : ℕ) else 0) (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
  simp

theorem countMode_pos (x : Config N) (i : Fin N) : 0 < countMode (x i) x := by
  rw [← cast_occNat]
  exact_mod_cast occNat_pos x i

theorem occNat_perm (x : Config N) (σ : Equiv.Perm (Fin N)) (p : Wave) :
    occNat p (x ∘ σ) = occNat p x :=
  Equiv.sum_comp σ (fun i ↦ if x i = p then 1 else 0)

theorem wave_ne_neg (hp : p ≠ 0) : p ≠ -p := by
  intro he
  exact hp (by
    ext i
    have h := congrFun he i
    simp only [Pi.neg_apply, Pi.zero_apply] at h ⊢
    omega)

def tick (p k : Wave) : ℝ := if p = k then 1 else 0

theorem tick_nonneg (p k : Wave) : 0 ≤ tick p k := by unfold tick; split <;> norm_num

theorem count_change (hij : i ≠ j)
    (hs : ∀ a, a ≠ i → a ≠ j → y a = x a) (k : Wave) :
    countMode k y + tick (x i) k + tick (x j) k =
    countMode k x + tick (y i) k + tick (y j) k := by
  have he : countMode k y - countMode k x =
      ∑ a : Fin N, if a = i then tick (y i) k - tick (x i) k else
        if a = j then tick (y j) k - tick (x j) k else 0 := by
    rw [countMode, countMode, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases hi : a = i
    · subst a; simp [tick]
    by_cases hj : a = j
    · subst a; simp [hi, tick]
    simp [hi, hj, hs a hi hj]
  have hs' : (∑ a : Fin N, if a = i then tick (y i) k - tick (x i) k else
        if a = j then tick (y j) k - tick (x j) k else 0) =
      (∑ a : Fin N, if a = i then tick (y i) k - tick (x i) k else 0) +
      (∑ a : Fin N, if a = j then tick (y j) k - tick (x j) k else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a = i
    · subst a; simp [hij]
    simp [ha]
  rw [hs'] at he
  simp only [sum_ite_eq', mem_univ, ite_true] at he
  linarith

theorem transfer_change (x : Config N) (hij : i ≠ j) (q k : Wave) :
    countMode k (x + transfer i j q) + tick (x i) k + tick (x j) k =
    countMode k x + tick (x i + q) k + tick (x j - q) k := by
  have h := count_change (y := x + transfer i j q) (x := x) hij
    (fun a hi hj ↦ by simp [transfer, hi, hj]) k
  simpa only [Pi.add_apply, transfer_fst hij, transfer_snd hij, sub_eq_add_neg] using h

def Balanced (x : Config N) := ∀ p, countMode p x = countMode (-p) x

theorem Balanced.transfer (hx : Balanced x) (hij : i ≠ j) (h : x j = -x i)
    (q : Wave) : Balanced (x + CoulombBEC.transfer i j q) := by
  intro k
  have h1 := transfer_change x hij q k
  have h2 := transfer_change x hij q (-k)
  rw [h, show -x i - q = -(x i + q) by abel, hx k] at h1
  rw [h, show -x i - q = -(x i + q) by abel] at h2
  simp only [tick, neg_eq_iff_eq_neg, neg_neg] at h1 h2
  linarith

theorem balanced_pair_or_swap (hx : Balanced x) (hij : i ≠ j)
    (hq : q ≠ 0) (hy : Balanced (x + transfer i j q)) :
    x i + q = x j ∨ x j = -x i := by
  by_cases hs : x i + q = x j
  · exact Or.inl hs
  right
  have h1 : x i + q ≠ x i := by simpa using hq
  have h2 : x j - q ≠ x j := by simpa using hq
  have h3 : x j - q ≠ x i := fun h ↦ hs (sub_eq_iff_eq_add.mp h).symm
  have hp (k : Wave) (hk : k ≠ 0) (hm : k = x i ∨ k = x j)
      (h4 : x i + q ≠ k) (h5 : x j - q ≠ k)
      (h6 : x i ≠ -k) (h7 : x j ≠ -k) : False := by
    have ha := transfer_change x hij q k
    have hb := transfer_change x hij q (-k)
    have hh := tick_nonneg (x i + q) (-k)
    have hg := tick_nonneg (x j - q) (-k)
    rw [hy k, hx k, show tick (x i + q) k = 0 from ite_eq_right h4,
      show tick (x j - q) k = 0 from ite_eq_right h5] at ha
    rw [show tick (x i) (-k) = 0 from ite_eq_right h6,
      show tick (x j) (-k) = 0 from ite_eq_right h7] at hb
    rcases hm with rfl | rfl
    · rw [show tick (x i) (x i) = 1 from ite_eq_left rfl] at ha
      linarith only [ha,hb,hh,hg,tick_nonneg (x j) (x i)]
    rw [show tick (x j) (x j) = 1 from ite_eq_left rfl] at ha
    linarith only [ha,hb,hh,hg,tick_nonneg (x i) (x j)]
  by_contra hn
  by_cases hi : x i = 0
  · have hj : x j ≠ 0 := by simpa [hi] using hn
    exact hp _ hj (.inr rfl) hs h2 (by simpa [hi] using hj) (wave_ne_neg hj)
  exact hp _ hi (.inl rfl) h1 h3 (wave_ne_neg hi) hn

theorem count_creation (hij : i ≠ j) (hi : x i = 0) (hj : x j = 0) (p k : Wave) :
    countMode k (x + transfer i j p) + 2 * tick 0 k =
      countMode k x + tick p k + tick (-p) k := by
  have h := transfer_change x hij p k
  rw [hi, hj, zero_add, zero_sub] at h
  linarith

theorem count_creation_same (hij : i ≠ j) (hi : x i = 0) (hj : x j = 0) (hp : p ≠ 0) :
    countMode p (x + transfer i j p) = countMode p x + 1 := by
  simpa [tick, Ne.symm hp, Ne.symm (wave_ne_neg hp)] using count_creation hij hi hj p p

theorem count_creation_zero (hij : i ≠ j) (hi : x i = 0) (hj : x j = 0) (hp : p ≠ 0) :
    countMode 0 (x + transfer i j p) + 2 = countMode 0 x := by
  simpa [tick, hp] using count_creation hij hi hj p 0

theorem count_creation_other (hij : i ≠ j) (hi : x i = 0) (hj : x j = 0)
    (hk : k ≠ 0) (hp : k ≠ p) (hn : k ≠ -p) :
    countMode k (x + transfer i j p) = countMode k x := by
  simpa [tick, Ne.symm hk, Ne.symm hp, Ne.symm hn] using count_creation hij hi hj p k

end CoulombBEC
