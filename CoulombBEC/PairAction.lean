module

public import CoulombBEC.PairFrequency
public import CoulombBEC.Dominated
public import CoulombBEC.Operator

/-!
# Physical-space action of a pair kernel on a labelled wave
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {i j : Fin N} {U : Site → ℂ}
    {F G : FieldFn N} {f g : Amp N}

def pairAct (i j : Fin N) (U : Site → ℂ) (F : FieldFn N) : FieldFn N :=
  fun X ↦ U (relativeSite i j X) * F X

def corrAbs (f g : Amp N) (u : Config N) :=
  corr (fun x ↦ |f x|) (fun x ↦ |g x|) u

theorem corrAbs_nonneg (f g : Amp N) (u : Config N) : 0 ≤ corrAbs f g u :=
  tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem corrAbs_bound (hf : Square f) (hg : Square g) (u : Config N) :
    |corr f g u| ≤ corrAbs f g u := by
  simpa only [corr,corrAbs,abs_mul] using abs_tsum (hf.corr_sum hg u)

theorem RealWave.pair_against (hf : RealWave F f) (hg : RealWave G g) (h : i ≠ j)
    (hu : MemLp U 2 volume) (ht : MemLp (pairAct i j U F) 2 volume)
    (hc : Summable fun q ↦ ‖siteCoeff U q‖ * corrAbs f g (transfer i j q)) :
    HasSum (fun q ↦ siteCoeff U q * (corr f g (transfer i j q) : ℂ))
      (wavePair G (pairAct i j U F)) := by
  let a (q : Wave) (x : Config N) :=
    (g x : ℂ) * (siteCoeff U q * (f (x-transfer i j q) : ℂ))
  have he (q : Wave) : HasSum (fun x ↦ ‖a q x‖)
      (‖siteCoeff U q‖ * corrAbs f g (transfer i j q)) := by
    apply (Equiv.addRight (transfer i j q)).hasSum_iff.mp
    refine ((hf.square.abs.corr_sum hg.square.abs (transfer i j q)).hasSum.mul_left
      ‖siteCoeff U q‖).congr_fun fun x ↦ ?_
    change ‖a q (x + transfer i j q)‖ = _
    unfold a
    rw [add_sub_cancel_right,_root_.norm_mul,_root_.norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    ring
  have ha : Summable (Function.uncurry a) := by
    apply Summable.of_norm
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun q ↦ (he q).summable,?_⟩
    simpa only [Function.uncurry_apply_pair, fun q ↦ (he q).tsum_eq] using hc
  have hb (q) : ∑' x, a q x = siteCoeff U q * (corr f g (transfer i j q) : ℂ) := by
    rw [← (Equiv.addRight (transfer i j q)).tsum_eq (a q),corr,
      Complex.ofReal_tsum,← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    simp only [a,Equiv.coe_addRight,add_sub_cancel_right,Complex.ofReal_mul]
    ring
  have hd (x) : ∑' q, a q x = conj (fc G x) * fc (pairAct i j U F) x := by
    rw [hg.formula,Complex.conj_ofReal]
    exact ((hf.pair_product h hu x).mul_left _).tsum_eq
  have hh := fourier_prod hg.lp ht
  simp_rw [← hb]
  have hp : Summable fun q ↦ ∑' x, a q x := ha.prod
  rw [hp.hasSum_iff,← ha.tsum_comm]
  simp_rw [hd]
  exact hh.tsum_eq

end CoulombBEC
