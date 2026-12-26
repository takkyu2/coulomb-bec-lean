module

public import CoulombBEC.StressTrace

/-!
# Cancellation of the ground-state logarithmic derivative in the electric trace
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {ψ z : Amp N} {p : Wave} {j : Fin N}
    {A B P R : FieldFn N}

theorem stressTrace_pair (ha : RealWave A ψ) (hb : RealWave B z)
    (hp : RealWave P (longitudinal ℓ j p ψ)) (hr : RealWave R (longitudinal ℓ j p z))
    (ht : Transverse A P) (s : Finset Wave) (c : Wave → ℝ) :
    (stressTrace ℓ p s c ψ z j : ℂ) =
      wavePair (fun X ↦ character (-kick j p) X * relativeGrad A B P R X)
        (fun X ↦ fieldValue s c j X * A X) := by
  have ha' := ha.tagged s c j
  have hp' := hp.tagged s c j
  have hb' := hb.move (kick j p)
  have hr' := hr.move (kick j p)
  rw [stressTrace,Complex.ofReal_add,← hr'.integral_dot ha',← hb'.integral_dot hp']
  erw [← integral_add ((conjugate_lp hr'.lp).integrable_mul ha'.lp)
    ((conjugate_lp hb'.lp).integrable_mul hp'.lp)]
  refine integral_congr_ae ?_
  filter_upwards [ht.nz,ht.re,ht.im] with X hn he hi
  simp only [Pi.mul_apply,relativeGrad,map_mul,map_sub,map_div₀,he,hi]
  field_simp
  ring

variable {b : Box} {f g : Amp b.N}

theorem stressTrace_bound (h : Ground b f) (hg : Domain b.side g)
    (p : Wave) (s : Finset Wave) (c : Wave → ℝ) :
    (∑ j, stressTrace b.side p s c f g j)^2 ≤
      energy b.side p * shiftForm b.side (form b.side f) g g * fieldPower s c f := by
  obtain ⟨F,hf⟩ := h.1.real_wave
  obtain ⟨G,hz⟩ := hg.real_wave
  obtain ⟨M,hm⟩ := h.1.momentum_fields
  obtain ⟨Y,hy⟩ := hg.momentum_fields
  let V j := relativeGrad F G (blockDir b.side p M j) (blockDir b.side p Y j)
  obtain ⟨hv,ht⟩ := h.parallel_relative hg hf hz hm hy p
  unfold fieldPower
  refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f := fun j ↦ normSq (V j))
    (g := fun j ↦ mass (taggedField s c f j)) (fun _ _ ↦ normSq_nn _)
    (fun j _ ↦ ?_) ?_) (mul_le_mul_of_nonneg_right ht (sum_nonneg fun _ _ ↦ ?_))
  · rw [← (hf.tagged s c j).mass_eq]; exact normSq_nn _
  · intro j _
    rw [← (hf.tagged s c j).mass_eq]
    have hp := blockDir_real hm p j
    exact wavePair_phase_le (hv j) (hf.tagged s c j).lp _ (stressTrace_pair hf hz hp
      (blockDir_real hy p j) (h.transverse hf hp) s c)
  · exact tsum_nonneg fun _ ↦ sq_nonneg _

theorem projected_square (b : Box) (P : ℝ) (p q : Wave) :
    projected b.side P p q ^ 2 ≤ energy b.side p * green b.side q := by
  by_cases hq : q = 0
  · simp [hq,green]
  have h := forceTaper_bounds b.side P q
  have hl := energy_pos b.side_pos hq
  rw [projected,mul_pow,green,← mul_div_assoc,mul_one,le_div_iff₀ hl,mul_right_comm,
    mul_comm _ (energy b.side q)]
  exact (mul_le_of_le_one_right (by positivity) (by nlinarith [h.1,h.2])).trans
    (projection_sq b.side_pos _ _)

theorem regularBracket_bound (h : Ground b f) (hg : Domain b.side g)
    (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) {p : Wave} (hp : p ≠ 0) {P : ℝ} (hP : 0 < P) :
    regularBracket b P p f g ^ 2 ≤ shiftForm b.side (form b.side f) g g *
      (energy b.side p ^ 2 * b.volume * electricCost P / 4) := by
  have hn := b.num_pos
  have ht := energy_pos b.side_pos hp
  have hu : underRadius b.side P (waveBall b P) := fun _ hq ↦ by rwa [waveBall_mem] at hq
  have hc := h.electric_scaled hl hd hu hP ht (c := projected b.side P p)
    (fun q _ ↦ projected_square b P p q)
  rw [regularBracket,div_pow,div_le_iff₀ (by positivity)]
  refine (stressTrace_bound h hg p _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left hc (mul_nonneg ht.le (h.bottom.nonneg hg))).trans_eq ?_
  ring

end CoulombBEC
