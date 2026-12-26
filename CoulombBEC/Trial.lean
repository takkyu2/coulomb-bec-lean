module

public import CoulombBEC.Labels

/-!
# A canonical paired Fourier vector of finite support
-/

@[expose] public section
noncomputable section
open Real Finset

namespace CoulombBEC

/-- Finite, reflection-symmetric support, without an ordering of pairs. -/
structure Band where
  modes : Finset Wave
  nonzero : ∀ p ∈ modes, p ≠ 0
  symm : ∀ p ∈ modes, -p ∈ modes
  z : Wave → ℝ
  even : ∀ p, z (-p) = z p
  nonneg : ∀ p, 0 ≤ z p
  small : ∀ p, z p < 1
  off : ∀ p ∉ modes, z p = 0

namespace Band

variable {N : ℕ} {x y : Config N} {p q : Wave} {i j : Fin N}

def Active (B : Band) (x : Config N) : Prop :=
  Balanced x ∧ ∀ k, k ≠ 0 → k ∉ B.modes → countMode k x = 0

open scoped Classical in
def coeff (B : Band) (x : Config N) : ℝ :=
  if B.Active x then (-1) ^ (occNat 0 x / 2) *
    √((occNat 0 x).factorial *
      ∏ p ∈ B.modes, (B.z p ^ occNat p x * (occNat p x).factorial)) else 0

def trial (B : Band) (N : ℕ) : Amp N := B.coeff

theorem coeff_congr (B : Band) (he : ∀ p, countMode p x = countMode p y) :
    B.coeff x = B.coeff y := by
  have hh (p : Wave) : occNat p x = occNat p y := by
    exact_mod_cast (show (occNat p x : ℝ) = occNat p y by simp [he])
  have ha : B.Active x ↔ B.Active y := by simp only [Active, Balanced, he]
  by_cases h : B.Active x
  · simp only [coeff, hh, ite_eq_left h, ite_eq_left (ha.mp h)]
  simp only [coeff, ite_eq_right h, ite_eq_right (mt ha.mpr h)]

theorem boson (B : Band) (N : ℕ) : Boson (B.trial N) := by
  intro σ x
  apply B.coeff_congr
  intro p
  rw [← cast_occNat, ← cast_occNat, occNat_perm]

theorem active_of_ne {B : Band} (h : B.coeff x ≠ 0) : B.Active x := by
  by_contra hn
  simp [coeff, hn] at h

theorem Active.mem {B : Band} (h : B.Active x) (i : Fin N) (hi : x i ≠ 0) :
    x i ∈ B.modes := by
  by_contra hn
  exact (countMode_pos x i).ne' (h.2 _ hi hn)

theorem finite (B : Band) (N : ℕ) : (Function.support (B.trial N)).Finite := by
  refine (Set.Finite.pi' (fun _ : Fin N ↦ (B.modes.finite_toSet.insert (0 : Wave)))).subset ?_
  intro x hx i
  change x i = 0 ∨ x i ∈ B.modes
  exact or_iff_not_imp_left.mpr (active_of_ne (B := B) (x := x) hx |>.mem i)

theorem series (B : Band) (f : Config N → ℝ) (hf : ∀ x, B.coeff x = 0 → f x = 0) :
    Summable f := by
  refine summable_of_ne_finset_zero (s := (B.finite N).toFinset) fun x hx ↦ hf x ?_
  simpa [Function.mem_support, trial] using hx

theorem domain (B : Band) (N : ℕ) (ℓ : ℝ) : Domain ℓ (B.trial N) := by
  constructor <;> apply B.series <;> intro x hx <;> simp [trial, hx]

theorem active_zero (B : Band) (N : ℕ) : B.Active (0 : Config N) := by
  constructor
  · intro k; by_cases h : k = 0
    · simp [h]
    simp [countMode, h, Ne.symm h]
  intro k hk _
  simp [countMode, Ne.symm hk]

theorem coeff_zero_sq (B : Band) (N : ℕ) :
    B.coeff (0 : Config N) ^ 2 = (N.factorial : ℝ) := by
  have hp : (∏ p ∈ B.modes,
      B.z p ^ occNat p (0 : Config N) * ((occNat p (0 : Config N)).factorial : ℝ)) = 1 := by
    refine prod_eq_one fun p h ↦ ?_
    simp [occNat, Ne.symm (B.nonzero p h)]
  rw [coeff, ite_eq_left (B.active_zero N), hp, mul_one, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
  simp [occNat]

theorem mass_pos (B : Band) (N : ℕ) : 0 < mass (B.trial N) := by
  refine lt_of_lt_of_le ?_ ((B.domain N 1).point_le 0)
  change 0 < B.coeff (0 : Config N) ^ 2
  rw [coeff_zero_sq]
  exact_mod_cast Nat.factorial_pos N

end Band

end CoulombBEC
