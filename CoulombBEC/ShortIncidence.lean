module

public import CoulombBEC.AnnularKernel
public import CoulombBEC.IncidentSquare

/-!
# Physical estimates for a short Coulomb potential and its truncated force
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {R δ : ℝ}

def incidence (b : Box) (g : Site → ℝ) (X : Torus b.N) :=
  ∑ i : Fin b.N, (incident g i X / b.density)^2

theorem incidence_scale {v n : ℝ} (hv : 0 < v) (hn : 0 < n) (x y A B : ℝ) :
    n^2 * (x*(A/v) + n*y*(B/v)^2) / (n/v)^2 = n*(x*A/(n/v) + y*B^2) := by
  field_simp

theorem Ground.incidence_bound (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hF : RealWave F ψ) {g : Site → ℝ}
    (hi : Integrable g volume) (hg : ∀ y, 0 ≤ g y)
    (h2 : Integrable (fun y ↦ g y ^ 2) volume) {A B : ℝ}
    (ha : ∫ y, g y^2 = A / b.side^3) (hb : ∫ y, g y = B / b.side^3) :
    Integrable (incidence b g) (positionLaw F) ∧
      (∫ X, incidence b g X ∂positionLaw F) ≤ b.N *
        (marginalConstant 2 * A / b.density + marginalConstant 3 * B^2) := by
  obtain ⟨ht,he⟩ := h.incident_sq hl hd hF hi hg h2
  have hs : incidence b g = fun X ↦ (∑ i : Fin b.N, incident g i X ^ 2) / b.density^2 := by
    funext X
    simp only [incidence,div_pow,sum_div]
  rw [hs]
  refine ⟨ht.div_const (b.density^2),?_⟩
  rw [integral_div]
  rw [ha,hb] at he
  refine (div_le_div_of_nonneg_right he (sq_nonneg _)).trans_eq ?_
  exact incidence_scale b.vol_pos b.num_pos (marginalConstant 2) (marginalConstant 3) A B

theorem Ground.coulomb_ball (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hF : RealWave F ψ) (hr : 0 < R) (hs : R < b.side/2) :
    Integrable (incidence b (ballKernel b.side R 1)) (positionLaw F) ∧
      (∫ X, incidence b (ballKernel b.side R 1) X ∂positionLaw F) ≤ b.N *
        (marginalConstant 2 * (4*π*R) / b.density + marginalConstant 3 * (2*π*R^2)^2) := by
  have hi := ballKernel_int b.side_pos hr hs
  have he := ballKernel_integral b.side_pos hr hs
  refine h.incidence_bound hl hd hF (hi 1) (ballKernel_nn _ _ _) ?_ ?_ ?_
  · simp_rw [ballKernel_sq]; exact hi 0
  · simp_rw [ballKernel_sq,he 0]
    unfold ballMass
    push_cast
    ring
  · rw [he 1,ballMass]
    push_cast
    ring

theorem Ground.coulomb_annulus (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hF : RealWave F ψ) (hδ : 0 < δ) (hr : δ < R) (hs : R < b.side/2) :
    Integrable (incidence b (annKernel b.side δ R)) (positionLaw F) ∧
      (∫ X, incidence b (annKernel b.side δ R) X ∂positionLaw F) ≤ b.N *
        (marginalConstant 2 * (4*π*(δ⁻¹-R⁻¹)) / b.density +
          marginalConstant 3 * (4*π*(R-δ))^2) := by
  have ha := annKernel_second b.side_pos hδ hr hs
  have hb := annKernel_integral b.side_pos hδ hr hs
  have hp := b.side_pos
  have hk := sub_pos.mpr (one_div_lt_one_div_of_lt hδ hr)
  simp only [one_div] at hk
  have ht := sub_pos.mpr hr
  refine h.incidence_bound hl hd hF (Integrable.of_integral_ne_zero
    (hb.trans_ne (by positivity))) (annKernel_nn _ _ _) (Integrable.of_integral_ne_zero
    (ha.trans_ne (by positivity))) ?_ ?_
  · rw [ha]; ring
  · rw [hb]; ring

end CoulombBEC
