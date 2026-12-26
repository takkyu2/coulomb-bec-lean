module

public import CoulombBEC.UniformFlow

/-!
# Interior of a physical Coulomb shell and identities for the lifted coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

structure OpenShell (ℓ R ε : ℝ) (i j : Fin N) (X : Torus N) : Prop extends CutBand ℓ R ε where
  ne : i ≠ j
  inner : ε < sep ℓ i j X
  upper : sep ℓ i j X < R/2

namespace OpenShell

variable (h : OpenShell ℓ R ε i j X)
include h

theorem nonzero : 0 < sep ℓ i j X := h.small.trans h.inner

theorem near : sep ℓ i j X < ℓ/8 := by linarith [h.upper,h.pos,h.inside]

theorem around : ∀ᶠ Y in 𝓝 X, OpenShell ℓ R ε i j Y := by
  have hc : Continuous (sep ℓ i j) := pair_radius_cont _ _ _
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h.inner),
    hc.continuousAt.eventually (gt_mem_nhds h.upper)] with Y hy hz
  exact ⟨h.toCutBand,h.ne,hy,hz⟩

theorem coord (a : Three) : pairCoord ℓ i j a X = liftPair ℓ i j X a :=
  (pairCoord_local h.side h.near a).eq_of_nhds

theorem green : bandGreen ℓ R ε i j X = (sep ℓ i j X)⁻¹ := by
  rw [bandGreen,cut_one h.pos h.nonzero.le h.upper.le,cut_zero h.small h.inner.le,sub_zero,one_div]

theorem sum_sq : (∑ a, pairCoord ℓ i j a X ^ 2) = sep ℓ i j X ^ 2 := by
  simp only [h.coord,coord_sum_sq,liftPair,lift_norm h.side,sep]

omit h in
theorem pairing (p : Wave) :
    ∑ a, waveCoord ℓ p a * pairCoord ℓ i j a X = pairArgument ℓ p i j X := by
  simp only [pairArgument,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem normalize : (∑ a, pairCoord ℓ i j a X ^ 2) * bandGreen ℓ R ε i j X ^ 2 = 1 := by
  rw [h.sum_sq,h.green,inv_pow,mul_inv_cancel₀ (by have := h.nonzero; positivity)]

theorem y_norm (a : Three) : |pairCoord ℓ i j a X| ≤ sep ℓ i j X := by
  apply le_of_sq_le_sq _ h.nonzero.le
  rw [sq_abs,← h.sum_sq]
  exact single_le_sum (f := fun a ↦ pairCoord ℓ i j a X ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ a)

theorem y_orbit (a : Axis N) :
    ∀ᶠ t in 𝓝 (0:ℝ), OpenShell ℓ R ε i j (X + displacement ℓ t a) ∧
      liftPair ℓ i j (X + displacement ℓ t a) =
        liftPair ℓ i j X + (t*pairSign i j a.1) • axisUnit a.2 := by
  obtain ⟨x,rfl⟩ := wrap_onto h.side X
  have ht : Tendsto (fun t : ℝ ↦ wrap ℓ (x + t • axisBasis a)) (𝓝 0) (𝓝 (wrap ℓ x)) := by
    simpa only [zero_smul,add_zero] using (show Continuous
      (fun t : ℝ ↦ wrap ℓ (x + t • axisBasis a)) by fun_prop).tendsto 0
  have hm := ht.eventually h.around
  simp only [wrap_line] at hm
  exact hm.and (pair_orbit h.side (h.upper.trans (by linarith [h.outer,h.side])) a)

end OpenShell

end CoulombBEC
