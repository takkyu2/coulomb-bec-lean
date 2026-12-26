module

public import CoulombBEC.Torus

/-!
# One-particle position coordinates and partial translations in a labelled configuration
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset UnitAddTorus

namespace CoulombBEC

open scoped ComplexConjugate

abbrev Site := UnitAddTorus (Fin 3)

def waveFn (p : Wave) := mFourier p

theorem wave_product (p : Wave) (r : Site) :
    waveFn p r = ∏ a, fourier (p a) (r a) := rfl

@[simp] theorem wave_norm (p : Wave) (r : Site) : ‖waveFn p r‖ = 1 := by
  simp only [wave_product,norm_prod,fourier_apply,Circle.norm_coe,prod_const_one]

@[simp] theorem wave_zero (r : Site) : waveFn 0 r = 1 := by
  rw [waveFn,mFourier_zero,ContinuousMap.one_apply]

@[simp] theorem wave_at_zero (p : Wave) : waveFn p 0 = 1 := by
  simp [wave_product,fourier_apply]

theorem wave_neg (p : Wave) (r : Site) : waveFn (-p) r = conj (waveFn p r) := mFourier_neg
theorem wave_add (p q : Wave) (r : Site) :
    waveFn (p+q) r = waveFn p r * waveFn q r := mFourier_add
theorem wave_sub (p q : Wave) (r : Site) :
    waveFn (p-q) r = waveFn p r * conj (waveFn q r) := by rw [sub_eq_add_neg,wave_add,wave_neg]
theorem wave_translate (p : Wave) (r z : Site) :
    waveFn p (r+z) = waveFn p r * waveFn p z := by
  simp only [wave_product,Pi.add_apply,fourier_apply,smul_add,AddCircle.toCircle_add,
    Circle.coe_mul,prod_mul_distrib]
theorem wave_inv (p : Wave) (r : Site) : waveFn p (-r) = conj (waveFn p r) := by
  rw [← wave_neg]
  simp only [wave_product, Pi.neg_apply, fourier_apply, smul_neg, neg_smul]
theorem wave_difference (p : Wave) (r z : Site) :
    waveFn p (r-z) = waveFn p r * conj (waveFn p z) := by
  rw [sub_eq_add_neg,wave_translate,wave_inv]

variable {N : ℕ}

def site (X : Torus N) (i : Fin N) : Site := fun a ↦ X (i,a)
def place (i : Fin N) (r : Site) : Torus N := fun a ↦ if a.1 = i then r a.2 else 0
def replace (X : Torus N) (i : Fin N) (r : Site) := X + place i (r - site X i)

@[simp] theorem site_add (X Y : Torus N) (i : Fin N) :
    site (X+Y) i = site X i + site Y i := rfl

@[simp] theorem site_place (r : Site) (i : Fin N) : site (place i r) i = r := by
  ext a
  simp [site,place]

@[simp] theorem site_place_ne (r : Site) {i j : Fin N} (h : j ≠ i) : site (place i r) j = 0 := by
  ext a
  simp [site,place,h]

theorem place_add (i : Fin N) (r z : Site) :
    place i (r+z) = place i r + place i z := by
  ext a
  simp [place]
  split <;> simp

@[simp] theorem site_replace (X : Torus N) (i : Fin N) (r : Site) : site (replace X i r) i = r := by
  simp [replace]

@[simp] theorem site_replace_ne (X : Torus N) {i j : Fin N} (h : j ≠ i) (r : Site) :
    site (replace X i r) j = site X j := by simp [replace,h]

@[simp] theorem replace_place (X : Torus N) (i : Fin N) (z r : Site) :
    replace (X + place i z) i r = replace X i r := by
  simp only [replace,site_add,site_place,add_assoc,← place_add]
  congr 2
  abel

@[fun_prop] theorem continuous_site (i : Fin N) : Continuous (fun X : Torus N ↦ site X i) :=
  continuous_pi fun a ↦ continuous_apply (i,a)

@[fun_prop] theorem continuous_place (i : Fin N) : Continuous (place i) := by
  refine continuous_pi fun a ↦ ?_
  by_cases h : a.1 = i <;> simp [place,h,continuous_apply,continuous_const]

@[fun_prop] theorem continuous_replace (i : Fin N) :
    Continuous (fun p : Torus N × Site ↦ replace p.1 i p.2) := by
  unfold replace
  fun_prop

theorem character_place (k : Config N) (i : Fin N) (r : Site) :
    character k (place i r) = waveFn (k i) r := by
  rw [character_formula,Fintype.prod_prod_type,prod_eq_single i]
  · simp [place,wave_product]
  · intro j _ h
    simp [place,h,fourier_apply]
  · simp

theorem character_kick (i : Fin N) (p : Wave) (X : Torus N) :
    character (kick i p) X = waveFn p (site X i) := by
  rw [character_formula,Fintype.prod_prod_type,prod_eq_single i]
  · simp [site,wave_product]
  · intro j _ h
    simp [h]
  · simp

theorem wave_integral (p : Wave) : (∫ x : Site, waveFn p x) = if p = 0 then 1 else 0 := by
  by_cases hp : p = 0
  · simp [hp]
  have hf : MemLp (fun _ : Site ↦ (1 : ℂ)) 2 volume := memLp_const _
  have hh := hasSum_sq_mFourierCoeff (hf.toLp _)
  have hs := hh.summable.sum_le_tsum {-p,0} (fun _ _ ↦ sq_nonneg _)
  rw [hh.tsum_eq, sum_pair (neg_ne_zero.mpr hp)] at hs
  have he (q : Wave) : mFourierCoeff (hf.toLp _) q = ∫ x : Site, waveFn (-q) x := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    simp [waveFn]
  have hu : (∫ x, ‖hf.toLp (fun _ : Site ↦ (1:ℂ)) x‖ ^ 2) = 1 := by
    refine Eq.trans (integral_congr_ae (g := fun _ : Site ↦ (1:ℝ)) ?_) (by simp)
    filter_upwards [hf.coeFn_toLp] with x hx
    simp
  rw [he,he,hu] at hs
  simpa [hp] using hs

end CoulombBEC
