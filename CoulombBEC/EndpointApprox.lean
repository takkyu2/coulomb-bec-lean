module

public import CoulombBEC.EndpointSymmetry
public import CoulombBEC.MeshKernels

/-!
# Approximation of the canonical endpoint in positive symmetric step functions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {f : Amp b.N} {A : Torus b.N → ℝ} {ε : ℝ} {N : ℕ}

theorem waveSize_modulus (hf : MemLp (liftR A) 2 volume) (ha : ∀ X, 0 ≤ A X)
    {G : FieldFn b.N} (hg : MemLp G 2 volume) :
    waveSize (liftR (fun X ↦ ‖G X‖) - liftR A) ≤ waveSize (G - liftR A) := by
  apply Real.sqrt_le_sqrt
  exact integral_mono (normSq_int ((hg.norm.ofReal (K:=ℂ)).sub hf)) (normSq_int (hg.sub hf))
    (fun X ↦ by
      apply pow_le_pow_left₀ (norm_nonneg _)
      change ‖(‖G X‖:ℂ) - (A X:ℂ)‖ ≤ ‖G X - (A X:ℂ)‖
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha X)] using
        abs_norm_sub_norm_le (G X) (A X:ℂ))

theorem PureEndpoint.lp {g : Torus N → ℝ} (h : PureEndpoint g) :
    MemLp (liftR g) 2 volume :=
  (Complex.continuous_ofReal.comp h.cont).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem Ground.continuous_endpoint (h : Ground b f) (hf : RealWave (liftR A) f)
    (ha : ∀ X, 0 ≤ A X) (he : 0 < ε) :
    ∃ g, PureEndpoint g ∧ waveSize (liftR g - liftR A) ≤ ε := by
  have hq := (HeatPair.zero hf.lp b.side).cut_strong b.side_pos
  have ht := hq.sq.sqrt
  rw [Real.sqrt_zero] at ht
  obtain ⟨r,hr⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
  have hp := h.soft_endpoint hf r (half_pos he)
  refine ⟨_,hp,?_⟩
  have hg : MemLp (liftR (fun X ↦ ‖dampApprox b.side_pos (liftR A) 0 r X‖)) 2 volume :=
    (hq.seq r).norm.ofReal
  refine (waveSize_triangle hp.lp hg hf.lp).trans
    ((add_le_add (show _ ≤ ε/2 from ?_)
      ((waveSize_modulus hf.lp ha (hq.seq r)).trans (le_of_lt hr))).trans_eq (add_halves _))
  apply waveSize_cap _ (half_pos he).le
  exact ae_of_all _ fun X ↦ by
    simp [liftR,Complex.norm_real,abs_of_pos he]

end CoulombBEC
