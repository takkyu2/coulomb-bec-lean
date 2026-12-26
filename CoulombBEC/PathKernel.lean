module

public import CoulombBEC.PathMeasure

/-!
# Separating the free transitions and the interior potential factors
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {b : Box} {N n : ℕ} {m : ℕ+} {s E ρ : ℝ}

theorem bridge_factor {A : Type} (p : A → A → ℝ) (W : A → ℝ)
    (X : Fin (n+2) → A) :
    pathProd (bridgeLink p W n) X =
      (∏ i : Fin n, W (X i.castSucc.succ)) *
      (∏ i : Fin (n+1), p (X i.succ) (X i.castSucc)) := by
  unfold pathProd
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc
    (fun i : Fin (n+1) ↦ p (X i.succ) (X i.castSucc))]
  simp only [bridgeLink_end,bridgeLink_mid,interiorLink,prod_mul_distrib,mul_assoc]

def historyKernel (ℓ s : ℝ) (W : Torus N → ℝ) (X : History N n) :=
  (∏ i : Fin n, W (X i.castSucc.succ)) *
  (∏ i : Fin (n+1), jointHeat ℓ s (X i.succ - X i.castSucc))

def pointKernel (b : Box) (E s : ℝ) (X : History b.N n) :=
  historyKernel b.side s (boltzWeight b E s) X

def cappedKernel (b : Box) (E s ρ : ℝ) (X : History b.N n) :=
  historyKernel b.side s (capWeight b E s ρ) X

theorem cappedKernel_cont (b : Box) (E : ℝ) (hs : 0 < s) (hr : 0 < ρ) :
    Continuous (cappedKernel (n:=n) b E s ρ) :=
  (continuous_finsetProd _ fun i _ ↦ (capWeight_cont b E s hr).comp
    (continuous_apply i.castSucc.succ)).mul
    (continuous_finsetProd _ fun i _ ↦ (jointHeat_cont b.side_pos hs).comp
      ((continuous_apply i.succ).sub (continuous_apply i.castSucc)))

theorem grid_as_kernel (b : Box) (E s ρ : ℝ) (u : Sites b.N m → ℝ)
    (x : Fin (n+2) → Sites b.N m) :
    ensemble b E s ρ u x =
      cappedKernel b E s ρ (expandPath x) * (u (x 0) * u (x (Fin.last (n+1)))) := by
  rw [ensemble,bridgeChain,bridge_factor]
  have hh (a d : Sites b.N m) :
      gridFree b.side s m a d = jointHeat b.side s (meshConfig a - meshConfig d) := by
    simp only [gridFree,gridMatrix,twistedHeat,Pi.zero_apply,neg_zero,exp_zero,one_mul]
  simp_rw [hh]
  rw [mul_comm (u (x 0)),mul_assoc]
  rfl

theorem pointKernel_le (b : Box) (E ρ : ℝ) (hs : 0 < s) :
    ∀ᵐ X : History b.N n, pointKernel b E s X ≤ cappedKernel b E s ρ X := by
  have ha := eventually_all.mpr fun i : Fin (n+2) ↦
    (time_sample b.N i).quasiMeasurePreserving.ae (clearance_ae b.side_pos)
  filter_upwards [ha] with X hX
  refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) ?_)
    (prod_nonneg fun _ _ ↦ (jointHeat_pos b.side_pos hs _).le)
  intro i _
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (cappedEnergy_le ρ (hX i.castSucc.succ))) hs.le)

theorem pointKernel_pos (b : Box) (E : ℝ) (hs : 0 < s) (X : History b.N n) :
    0 < pointKernel b E s X := mul_pos (prod_pos fun _ _ ↦ exp_pos _)
      (prod_pos fun _ _ ↦ jointHeat_pos b.side_pos hs _)

end CoulombBEC
