module

public import CoulombBEC.Trial

/-!
# Exact adjacent amplitudes at fixed particle number
-/

@[expose] public section
noncomputable section
open Real Finset

namespace CoulombBEC

variable {N : ℕ} {x : Config N} {p : Wave} {i j : Fin N}

def holes (x : Config N) := countMode 0 x * (countMode 0 x - 1)

theorem holes_nonneg (x : Config N) : 0 ≤ holes x := by
  rw [holes, ← cast_occNat]
  cases occNat 0 x with
  | zero => simp
  | succ n => simp; positivity

theorem holes_pos (hij : i ≠ j) (hi : x i = 0) (hj : x j = 0) : 0 < holes x := by
  have hh : (2 : ℝ) ≤ countMode 0 x := by
    have hs := sum_le_sum_of_subset_of_nonneg (show ({i,j} : Finset (Fin N)) ⊆ univ
      from subset_univ _) (f := fun a ↦ tick (x a) 0) (fun _ _ _ ↦ tick_nonneg _ _)
    rw [sum_pair hij, hi, hj, show tick 0 0 = 1 from ite_eq_left rfl, one_add_one_eq_two] at hs
    exact hs
  unfold holes
  exact mul_pos (by linarith) (by linarith)

theorem holes_lower (x : Config N) : countMode 0 x - 1 ≤ √(holes x) := by
  rcases le_total (countMode 0 x) 1 with h | h
  · exact (sub_nonpos.mpr h).trans (Real.sqrt_nonneg _)
  exact Real.le_sqrt_of_sq_le (by unfold holes; nlinarith)

namespace Band

variable {B : Band}

theorem active_add (hij : i ≠ j) (hi : x i = 0) (hj : x j = 0) (hp : p ≠ 0) :
    B.Active (x + transfer i j p) ↔ B.Active x ∧ p ∈ B.modes := by
  have h1 (hm : p ∈ B.modes) (k : Wave) (hk : k ≠ 0) (hh : k ∉ B.modes) :
      countMode k (x + transfer i j p) = countMode k x :=
    count_creation_other hij hi hj hk (fun e ↦ hh (e.symm ▸ hm))
      (fun e ↦ hh (e.symm ▸ B.symm p hm))
  constructor
  · intro hy
    have hm := hy.mem i (by simp [hij, hi, hp])
    simp only [Pi.add_apply, transfer_fst hij, hi, zero_add] at hm
    refine ⟨⟨?_, fun k hk hh ↦ (h1 hm k hk hh).symm.trans (hy.2 k hk hh)⟩, hm⟩
    have h2 := hy.1.transfer hij (by simp [hij, hi, hj]) (-p)
    simpa using h2
  rintro ⟨hx,hm⟩
  exact ⟨hx.1.transfer hij (by simp [hi,hj]) p,
    fun k hk hh ↦ (h1 hm k hk hh).trans (hx.2 k hk hh)⟩

def factor (B : Band) (p : Wave) (x : Config N) :=
  B.z p ^ occNat p x * ((occNat p x).factorial : ℝ)

theorem factor_nonneg (B : Band) (p : Wave) (x : Config N) : 0 ≤ B.factor p x := by
  have := B.nonneg p
  unfold factor
  positivity

theorem prod_change (hx : Balanced x) (hij : i ≠ j) (hi : x i = 0) (hj : x j = 0)
    (hp : p ∈ B.modes) :
    (∏ k ∈ B.modes, B.factor k (x + transfer i j p)) =
      (B.z p * (countMode p x + 1)) ^ 2 * ∏ k ∈ B.modes, B.factor k x := by
  have hn := B.nonzero p hp
  have hy := hx.transfer hij (by simp [hi,hj]) p
  have hc : occNat p (x + transfer i j p) = occNat p x + 1 := by
    exact_mod_cast (show (occNat p (x + transfer i j p) : ℝ) =
      (occNat p x : ℝ) + 1 by simp only [cast_occNat, count_creation_same hij hi hj hn])
  have he (k : Wave) (hk : k ∈ B.modes) :
      B.factor k (x + transfer i j p) =
        (if k = p then B.z p * (countMode p x + 1) else 1) *
        (if k = -p then B.z p * (countMode p x + 1) else 1) * B.factor k x := by
    by_cases h : k = p
    · subst k
      simp [factor, hc, wave_ne_neg hn, Nat.factorial_succ, pow_succ]
      ring
    by_cases h' : k = -p
    · subst k
      have ha : occNat (-p) x = occNat p x := by
        exact_mod_cast (show (occNat (-p) x : ℝ) = occNat p x by simp only [cast_occNat, hx p])
      have hb : occNat (-p) (x + transfer i j p) = occNat p (x + transfer i j p) := by
        exact_mod_cast (show (occNat (-p) (x + transfer i j p) : ℝ) =
          occNat p (x + transfer i j p) by simp only [cast_occNat, hy p])
      simp [factor, h, ha, hb, hc, B.even, Nat.factorial_succ, pow_succ]
      ring
    have hd : occNat k (x + transfer i j p) = occNat k x := by
      exact_mod_cast (show (occNat k (x + transfer i j p) : ℝ) = occNat k x by
        simp only [cast_occNat, count_creation_other hij hi hj (B.nonzero k hk) h h'])
    simp [factor, hd, h, h']
  rw [prod_congr rfl he, prod_mul_distrib, prod_mul_distrib]
  simp [hp, B.symm p hp, sq]

theorem zero_change (hij : i ≠ j) (hi : x i = 0) (hj : x j = 0) (hp : p ≠ 0) :
    ((occNat 0 (x + transfer i j p)).factorial : ℝ) * holes x =
      (occNat 0 x).factorial ∧
    (-1 : ℝ) ^ (occNat 0 x / 2) = - (-1 : ℝ) ^ (occNat 0 (x + transfer i j p) / 2) := by
  have hc : occNat 0 (x + transfer i j p) + 2 = occNat 0 x := by
    exact_mod_cast (show (occNat 0 (x + transfer i j p) : ℝ) + 2 = occNat 0 x by
      simp only [cast_occNat, count_creation_zero hij hi hj hp])
  constructor
  · rw [holes, ← cast_occNat, ← hc, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [show occNat 0 x / 2 = occNat 0 (x + transfer i j p) / 2 + 1 by omega, pow_succ]
  ring

theorem ratio (B : Band) (hij : i ≠ j) (hi : x i = 0) (hj : x j = 0)
    (hp : p ≠ 0) :
    B.coeff (x + transfer i j p) * √(holes x) =
      -(B.z p * (countMode p x + 1)) * B.coeff x := by
  have he := active_add (B := B) hij hi hj hp
  by_cases hm : p ∈ B.modes
  · by_cases hx : B.Active x
    · have hy := he.mpr ⟨hx,hm⟩
      have h0 := zero_change hij hi hj hp
      simp only [coeff, ite_eq_left hy, ite_eq_left hx, h0.2]
      rw [mul_assoc, ← Real.sqrt_mul' _ (holes_nonneg x)]
      have h1 := prod_change hx.1 hij hi hj hm
      unfold factor at h1
      rw [h1, show ∀ a P w : ℝ, a * (w ^ 2 * P) * holes x = w ^ 2 * (a * holes x * P)
        from fun _ _ _ ↦ by ring, h0.1, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg (B.nonneg p) (by linarith [countMode_nonneg x p]))]
      ring
    simp only [coeff, ite_eq_right hx, ite_eq_right (mt (fun h ↦ (he.mp h).1) hx),
      zero_mul, mul_zero]
  simp only [coeff, B.off p hm, ite_eq_right (mt (fun h ↦ (he.mp h).2) hm),
    zero_mul, neg_zero]

end Band

end CoulombBEC
