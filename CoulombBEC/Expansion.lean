module

public import CoulombBEC.Locality
public import CoulombBEC.Contact
public import CoulombBEC.Sites

/-!
# Fourier polynomials on the full configuration space and identification of the diagonal trace
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {s : Finset (Config N)} {f : Amp N}

theorem torus_integrable {E : Type*} [NormedAddCommGroup E] {F : Torus N → E}
    (h : Continuous F) : Integrable F := h.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem character_integral (k : Config N) :
    (∫ x, character k x) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  simpa [hk,fc] using fc_const_ne 1 (neg_ne_zero.mpr hk)

def expansion (s : Finset (Config N)) (v : Config N → Config N) (f : Amp N) (X : Torus N) :=
  ∑ x ∈ s, (f x : ℂ) * character (v x) X

theorem expansion_continuous (s : Finset (Config N)) (v : Config N → Config N) (f : Amp N) :
    Continuous (expansion s v f) :=
  continuous_finsetSum s fun x _ ↦ continuous_const.mul (character (v x)).continuous

theorem expansion_int (s : Finset (Config N)) (v : Config N → Config N) (f : Amp N) :
    (∫ X, ‖expansion s v f X‖^2) =
    ∑ x ∈ s, ∑ y ∈ s, if v x = v y then f x * f y else 0 := by
  let G (x y : Config N) (X : Torus N) :=
    ((f x * f y : ℝ) : ℂ) * character (v x - v y) X
  have hi (x y) : Integrable (G x y) := torus_integrable
    (continuous_const.mul (character _).continuous)
  have hh (X : Torus N) : ‖expansion s v f X‖^2 =
      ∑ x ∈ s, ∑ y ∈ s, (G x y X).re := by
    have he := congrArg Complex.re (Complex.mul_conj' (expansion s v f X))
    rw [← Complex.ofReal_re (‖expansion s v f X‖^2),Complex.ofReal_pow,← he]
    simp only [expansion,map_sum,sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    unfold G
    rw [map_mul,Complex.conj_ofReal,sub_eq_add_neg,character_add,character_neg,
      Complex.ofReal_mul]
    congr 1
    ring
  have hr (x y) : Integrable (fun X ↦ (G x y X).re) := (hi x y).re
  simp_rw [hh]
  rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hr x y]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ fun y _ ↦ hr x y]
  refine sum_congr rfl fun y _ ↦ ?_
  refine (integral_re (hi x y)).trans ?_
  change (∫ X, G x y X).re = _
  simp only [G,integral_const_mul,character_integral,sub_eq_zero]
  split <;> simp

theorem expansion_inj (s : Finset (Config N)) (v : Config N → Config N) (f : Amp N)
    (hv : Set.InjOn v s) : (∫ X, ‖expansion s v f X‖^2) = ∑ x ∈ s, f x ^ 2 := by
  rw [expansion_int]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_eq_single_of_mem x hx (fun y hy h ↦ ite_eq_right (fun he ↦ h (hv hy hx he.symm)))]
  simp [sq]

theorem character_replace (x : Config N) (i : Fin N) (r : Site) (X : Torus N) :
    character x (replace X i r) =
      character (x - kick i (x i)) X * waveFn (x i) r := by
  rw [replace,character_translate,character_place,wave_difference,sub_eq_add_neg,
    character_add,character_neg,character_kick]
  ring

theorem expansion_contact (i j : Fin N) (X : Torus N) :
    expansion s id f (replace X i (site X j)) = expansion s (spectator i j) f X := by
  refine sum_congr rfl fun x _ ↦ ?_
  rw [id_eq,character_replace,spectator,transfer,show x - (kick i (x i) - kick j (x i)) =
    x - kick i (x i) + kick j (x i) by abel,
    character_add,character_kick]

theorem OnCore.contact_eq (hf : OnCore s f) :
    contact f = ∑ i, ∑ j ∈ univ.erase i,
      ∫ X, ‖expansion s id f (replace X i (site X j))‖^2 := by
  have hh (i j : Fin N) : HasSum (fun p ↦ if i = j then 0 else corr f f (transfer i j p))
      (if i = j then 0 else pairMatrix s (fun _ ↦ 1) i j f f) := by
    by_cases hij : i = j
    · simp [hij]
    · simpa only [ite_eq_right hij,one_mul] using pair_matrix_sum hf hf hij (fun _ ↦ 1)
  unfold contact pairs
  rw [(hasSum_sum (s := univ) (fun i _ ↦ hasSum_sum (s := univ) (fun j _ ↦ hh i j))).tsum_eq]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_erase_add _ _ (mem_univ i),ite_eq_left rfl,add_zero]
  refine sum_congr rfl fun j hj ↦ ?_
  simp only [ite_eq_right (Ne.symm (mem_erase.mp hj).1),expansion_contact,expansion_int,
    pairMatrix,one_mul]

end CoulombBEC
