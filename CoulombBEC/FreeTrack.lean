module

public import CoulombBEC.EndpointTracks
public import CoulombBEC.MeanContrast

/-!
# Discrete backward heat tracks in terminal coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ s : ℝ} {m : ℕ+} {n : ℕ} {b : Box} {τ : ℝ}

def stepMass (ℓ s : ℝ) (m : ℕ+) :=
  𝔼 a : Cell m.val, siteHeat ℓ s (meshSite a)

def freeTrack (ℓ s : ℝ) (m : ℕ+) (x : Fin n → Cell m.val) :=
  ∏ t : Fin n, siteHeat ℓ s (meshSite (originTrack x t.succ - originTrack x t.castSucc))

theorem freeTrack_pos (hl : 0 < ℓ) (hs : 0 < s) (m : ℕ+) (x : Fin n → Cell m.val) :
    0 < freeTrack ℓ s m x := prod_pos fun _ _ ↦ siteHeat_pos hl hs _

theorem origin_cons {A : Type} [AddCommGroup A] (x : Fin n → A) (a : A) :
    originTrack (Fin.cons a x) = Fin.cons a (originTrack x) := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [originTrack,Fin.snoc_last,← Fin.succ_last,Fin.cons_succ,originTrack,Fin.snoc_last]
  | cast i =>
    induction i using Fin.cases with
    | zero => simp [originTrack]
    | succ j =>
      rw [originTrack,Fin.snoc_castSucc,Fin.cons_succ,← Fin.succ_castSucc,
        Fin.cons_succ,originTrack,Fin.snoc_castSucc]

theorem freeTrack_cons (ℓ s : ℝ) (m : ℕ+) (x : Fin n → Cell m.val) (a : Cell m.val) :
    freeTrack ℓ s m (Fin.cons a x) =
      siteHeat ℓ s (meshSite (originTrack x 0 - a)) * freeTrack ℓ s m x := by
  rw [freeTrack,Fin.prod_univ_succ,origin_cons,freeTrack]
  simp only [Fin.cons_succ,Fin.castSucc_zero,Fin.cons_zero,← Fin.succ_castSucc]

theorem freeTrack_mass (ℓ s : ℝ) (m : ℕ+) (n : ℕ) :
    (𝔼 x : Fin n → Cell m.val, freeTrack ℓ s m x) = stepMass ℓ s m ^ n := by
  induction n with
  | zero => simp [freeTrack]
  | succ n ih =>
    rw [avg_cons,pow_succ',← ih,mul_expect]
    refine expect_congr rfl fun x _ ↦ ?_
    simp_rw [freeTrack_cons]
    rw [← expect_mul]
    exact congrArg (· * freeTrack ℓ s m x) (Fintype.expect_equiv
      (Equiv.subLeft (originTrack x 0)) _ (fun a ↦ siteHeat ℓ s (meshSite a)) (fun _ ↦ rfl))

theorem stepMass_limit (hl : 0 < ℓ) (hs : 0 < s) :
    Tendsto (stepMass ℓ s) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hc : Continuous (fun p : Site × Site ↦ siteHeat ℓ s p.2) :=
    (siteHeat_cont hl hs).comp continuous_snd
  filter_upwards [site_quadrature hc (half_pos he)] with m hm
  simpa only [Real.dist_eq,stepMass,siteHeat_mass hl hs] using (hm 0).trans_lt (half_lt_self he)

end CoulombBEC
