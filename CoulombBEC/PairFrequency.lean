module

public import CoulombBEC.TaggedObservable
public import CoulombBEC.RelativeSite
public import CoulombBEC.Expansion

/-!
# Fourier support of pair multipliers on the full configuration torus
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {i j : Fin N} {k : Config N} {U : Site → ℂ}

theorem character_transfer (i j : Fin N) (q : Wave) (X : Torus N) :
    character (transfer i j q) X = waveFn q (relativeSite i j X) := by
  rw [transfer,sub_eq_add_neg,character_add,character_neg,character_kick,character_kick,
    relativeSite,wave_difference]

theorem transfer_injective (h : i ≠ j) : Function.Injective (transfer i j) := by
  intro p q he
  simpa [h] using congrFun he i

theorem fc_relative_support (h : i ≠ j) (hf : fc (U ∘ relativeSite i j) k ≠ 0) :
    k = transfer i j (k i) := by
  have hz (Y : Torus N) (hy : site Y i = site Y j) : character k Y = 1 := by
    have hx := fc_translate (U ∘ relativeSite i j) Y k
    have hh : (fun X ↦ (U ∘ relativeSite i j) (X+Y)) = U ∘ relativeSite i j := by
      funext X
      simp [relativeSite,hy]
    rw [hh] at hx
    exact mul_right_cancel₀ hf (hx.symm.trans (one_mul _).symm)
  have he (X : Torus N) : character k X = character (transfer i j (k i)) X := by
    let z := relativeSite i j X
    have hu : site (X + place i (-z)) i = site (X + place i (-z)) j := by
      simp [z,relativeSite,h.symm]
    have hh := hz _ hu
    rw [character_translate,character_place,wave_inv] at hh
    rw [character_transfer]
    have hp : waveFn (k i) z * conj (waveFn (k i) z) = 1 := by
      rw [Complex.mul_conj,← Complex.sq_norm,wave_norm]
      simp
    exact mul_right_cancel₀ (show conj (waveFn (k i) z) ≠ 0 by
      exact right_ne_zero_of_mul (hp.trans_ne one_ne_zero)) (hh.trans hp.symm)
  have hx (X) : character (k-transfer i j (k i)) X = 1 := by
    rw [sub_eq_add_neg,character_add,character_neg,he,Complex.mul_conj,
      ← Complex.sq_norm,character_norm]
    simp
  have hm := character_integral (k-transfer i j (k i))
  by_contra hn
  simp [hx,sub_ne_zero.mpr hn] at hm

def siteCoeff (U : Site → ℂ) (q : Wave) := ∫ z, waveFn (-q) z * U z

theorem fc_relative (h : i ≠ j) (hu : MemLp U 2 volume) (q : Wave) :
    fc (U ∘ relativeSite i j) (transfer i j q) = siteCoeff U q := by
  have hm := relativeSite_preserving h
  have ha : AEStronglyMeasurable (fun z ↦ waveFn (-q) z * U z) volume :=
    (waveFn (-q)).continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable
  have hv := integral_map hm.measurable.aemeasurable
    (show AEStronglyMeasurable (fun z ↦ waveFn (-q) z * U z)
      (volume.map (relativeSite i j)) by rw [hm.map_eq]; exact ha)
  rw [hm.map_eq] at hv
  simp only [fc,← transfer_neg,character_transfer,Function.comp_apply,siteCoeff]
  exact hv.symm

theorem RealWave.pair_product {F : FieldFn N} {f : Amp N} (hf : RealWave F f)
    (h : i ≠ j) (hu : MemLp U 2 volume) (x : Config N) :
    HasSum (fun q ↦ siteCoeff U q * (f (x - transfer i j q) : ℂ))
      (fc (fun X ↦ U (relativeSite i j X) * F X) x) := by
  have hr := hf.product_fc (hu.comp_measurePreserving (relativeSite_preserving h)) x
  have he (k) (hk : k ∉ Set.range (transfer i j)) : fc (U ∘ relativeSite i j) k = 0 := by
    by_contra hn
    exact hk ⟨k i,(fc_relative_support h hn).symm⟩
  have hh := ((transfer_injective h).hasSum_iff (fun k hk ↦ by
    rw [he k hk,zero_mul])).mpr hr
  refine hh.congr_fun fun q ↦ ?_
  simp only [Function.comp_apply,fc_relative h hu]

end CoulombBEC
