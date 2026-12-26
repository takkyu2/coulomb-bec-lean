module

public import CoulombBEC.Placement

/-!
# Updating one of two distinct labels does not alter the other orbital
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {i j : Fin N} {W : Torus N → ℝ} {F : FieldFn N}
variable {ι : Type} {L : ι → Site → ℂ} {U : Site → ℝ} {c : ℝ}
variable {a : Fin N → Option ι} {k : Fin N}

def pairRead (L : ι → Site → ℂ) (U : Site → ℝ) (a : Fin N → Option ι)
    (i j : Fin N) (X : Torus N) := readPair L U (site X i) (site X j) (a i) (a j)

theorem place_read (hL : ∀ r, SiteTrial ℓ c (L r)) (hu : Integrable U volume)
    (he : ∀ z, U (-z) = U z) (hij : i ≠ j) (hk : a k = none) (r : ι) (X : Torus N) :
    Integrable (fun z ↦ pairRead L U a i j (replace X k z) * ‖L r z‖^2) volume ∧
    (∫ z, pairRead L U a i j (replace X k z) * ‖L r z‖^2) =
      pairRead L U (Function.update a k (some r)) i j X := by
  have hc := fun s ↦ (hL s).cont
  have hr : Continuous (fun z ↦ ‖L r z‖^2) := (hc r).norm.pow 2
  by_cases hi : i = k
  · subst i
    simp only [pairRead,hk,site_replace,site_replace_ne _ hij.symm,Function.update_self,
      Function.update_of_ne hij.symm]
    exact ⟨int_times_cont (readPair_fst hc hu _ _) hr,rfl⟩
  by_cases hj : j = k
  · subst j
    simp only [pairRead,hk,site_replace,site_replace_ne _ hi,Function.update_self,
      Function.update_of_ne hi,readPair_swap hc hu he (site X i)]
    exact ⟨int_times_cont (readPair_fst hc hu _ _) hr,rfl⟩
  simp only [pairRead,site_replace_ne _ hi,site_replace_ne _ hj,Function.update_of_ne hi,
    Function.update_of_ne hj,integral_const_mul,(hL r).mass,mul_one]
  exact ⟨(cont_int hr).const_mul _,trivial⟩

def menuEnergy (b : Box) (L : ι → Site → ℂ) (U : Site → ℝ) (a : Fin b.N → Option ι)
    (X : Torus b.N) :=
  (4*b.density)⁻¹ * ∑ i, ∑ j ∈ univ.erase i, pairRead L U a i j X

variable {b : Box}

theorem place_energy (hL : ∀ r, SiteTrial ℓ c (L r)) (hu : Integrable U volume)
    (he : ∀ z, U (-z) = U z) {a : Fin b.N → Option ι} {k : Fin b.N}
    (hk : a k = none) (r : ι) :
    placeCost k (L r) (menuEnergy b L U a) = menuEnergy b L U (Function.update a k (some r)) := by
  funext X
  have hh (i : Fin b.N) (j) (hj : j ∈ univ.erase i) :=
    place_read hL hu he (ne_of_mem_erase hj).symm hk r X
  rw [placeCost_eq]
  simp only [menuEnergy,mul_assoc,sum_mul]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦
    integrable_finsetSum _ fun j hj ↦ (hh i j hj).1)]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j hj ↦ (hh i j hj).1]
  exact sum_congr rfl fun j hj ↦ (hh i j hj).2

end CoulombBEC
