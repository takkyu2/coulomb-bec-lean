module

public import CoulombBEC.HeatPositive

/-!
# Coulomb smearing with the background constant kept explicit
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ t : ℝ} {s : Finset (Config N)} {f : Amp N} {i j : Fin N}

theorem OnCore.heat_identity (hf : OnCore s f) (hij : i ≠ j) (ℓ t : ℝ) :
    pairMatrix s (integratedHeat ℓ t) i j f f =
    t * mass f + pairMatrix s (green ℓ) i j f f - pairMatrix s (smoothGreen ℓ t) i j f f := by
  apply (pair_matrix_sum hf hf hij _).unique
  refine (((hasSum_ite_eq (0:Wave) (t * mass f)).add
    (pair_matrix_sum hf hf hij (green ℓ))).sub
    (pair_matrix_sum hf hf hij (smoothGreen ℓ t))).congr_fun ?_
  intro p
  by_cases hp : p = 0
  · simp [hp,integratedHeat,smoothGreen,corr_self_zero]
  · simp [hp,integratedHeat,sub_mul]

theorem OnCore.pair_smear (hf : OnCore s f) (hij : i ≠ j) (hℓ : 0 < ℓ) (ht : 0 ≤ t) :
    pairMatrix s (smoothGreen ℓ t) i j f f ≤
      pairMatrix s (green ℓ) i j f f + t * mass f := by
  have hh := pair_integrated_nonneg hℓ ht s i j f
  rw [hf.heat_identity hij ℓ t] at hh
  linarith

def measured (ℓ t : ℝ) (k : Fin N) (f : Amp N) (c : Wave) : Amp N :=
  fun x ↦ packet ℓ t (x k) c * f x

theorem OnCore.measured (hf : OnCore s f) (ℓ t : ℝ) (k : Fin N) (c : Wave) :
    OnCore s (CoulombBEC.measured ℓ t k f c) := by
  intro x hx
  simp [CoulombBEC.measured,hf x hx]

def twiceAffected (i j k : Fin N) : ℝ :=
  (if i = k then 1 else 0) + (if j = k then 1 else 0)

def smearing (ℓ t : ℝ) (i j k : Fin N) (p : Wave) :=
  if i = k ∨ j = k then smoothGreen ℓ t p else green ℓ p

theorem spectator_heat (hij : i ≠ j) {x y : Config N}
    (he : spectator i j x = spectator i j y) (k : Fin N) (ℓ t : ℝ) :
    green ℓ (y i - x i) * heat ℓ t (y k - x k) =
      smearing ℓ t i j k (y i - x i) := by
  have hy := congrFun ((same_spectator _ _ _ _).mp he) k
  by_cases hi : i = k
  · subst k; simp [smearing,smoothGreen,heat,mul_comm]
  by_cases hj : j = k
  · subst k
    simp [hij] at hy
    have hh : y j - x j = -(y i - x i) := by rw [hy]; abel
    rw [hh,heat_neg]
    simp [smearing,smoothGreen,heat,mul_comm]
  simp [transfer,Ne.symm hi,Ne.symm hj] at hy
  simp [hy,smearing,hi,hj]

theorem measured_pair (hℓ : 0 < ℓ) (ht : 0 < t) (hij : i ≠ j)
    (k : Fin N) (s : Finset (Config N)) (f : Amp N) :
    HasSum (fun c ↦ pairMatrix s (green ℓ) i j (measured ℓ t k f c) (measured ℓ t k f c))
      (partitionZ ℓ t * pairMatrix s (smearing ℓ t i j k) i j f f) := by
  simp only [pairMatrix, mul_sum]
  refine hasSum_sum fun x _ ↦ hasSum_sum fun y _ ↦ ?_
  by_cases he : spectator i j x = spectator i j y
  · simp only [he,↓reduceIte,measured,← spectator_heat hij he]
    convert (packet_overlap hℓ ht (x k) (y k)).mul_right (green ℓ (y i - x i) * f x * f y)
      using 1
    · ext; ring
    · ring
  · simp [he]

end CoulombBEC
