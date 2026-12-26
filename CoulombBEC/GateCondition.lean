module

public import CoulombBEC.GateRates

/-!
# Simultaneous suitability of sampling sites for arbitrary centers of quadratic growth
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Q : Type} [Fintype Q] {b : Box} {τ L a : ℝ} {z : Q → Site}
    {f : Amp b.N} {F : FieldFn b.N}

structure Gate where
  p : Pricing
  R : ℝ
  L : ℝ
  w : Finset Space
  t : Finset Space
  a : ℝ
  B : ℝ
  scale : OuterScale p R
  cover : ProbeCover R w
  net : ProbeNet t
  pos : 0 < a
  rule : TripRule p L (R+1) a B

namespace Gate

variable (g : Gate)

def radius := g.R+1
def count := deficitRate g.p g.R
def level := readyLevel g.p g.R g.L g.w+1
def horizon := min 1 (1/tripCost g.B)
def base := min (siteRate g.p g.R g.w g.t / 2) (tripRate g.radius g.a)
def rate := witnessRate 2 g.base
def density := max (max 1 (witnessScale (Fintype.card (Alert g.w g.t)) (fixedRate g.p g.R g.w)))
  (max (2/tripRate g.radius g.a) (witnessScale 2 g.base))

theorem radius_floor : 41 ≤ g.radius := by unfold radius; linarith only [g.scale.size]
theorem radius_pos : 0 < g.radius := by linarith only [g.radius_floor]
theorem count_pos : 0 < g.count := deficitRate_pos _ (by linarith only [g.scale.size])
theorem level_pos : 0 < g.level := add_pos (readyLevel_pos ..) zero_lt_one
theorem horizon_pos : 0 < g.horizon := lt_min zero_lt_one (one_div_pos.mpr (tripCost_pos _))
theorem density_floor : 1 ≤ g.density := le_trans (le_max_left ..) (le_max_left ..)
theorem rate_pos : 0 < g.rate := witnessRate_pos (by norm_num) (lt_min (half_pos
  (siteRate_pos _ (by linarith only [g.scale.size]) g.cover _)) (tripRate_pos g.radius_pos.le g.pos))

def blocked (j : PathGrid b τ) (x : Site) (y : j.Path) :=
  j.unready g.radius g.count g.level g.t x y ∨ j.excess g.radius g.a x y

theorem simultaneous [Nonempty Q] (h : Ground b f) (hF : RealWave F f)
    (hl : 3*g.radius < b.side/2) (hd : g.density ≤ b.density)
    (hz : WideSites b.side g.R z) (ha : AreaCount b.side g.L z)
    (hτ : 0 < τ) (ht : τ ≤ g.horizon) :
    ∀ᶠ j in refinements b τ (form b.side f) F, j.chance (form b.side f)
      (fun y ↦ ∀ q, g.blocked j (z q) y) ≤
      exp (-(g.rate*b.density*Fintype.card Q)) := by
  rw [density,max_le_iff,max_le_iff,max_le_iff] at hd
  rw [horizon,le_min_iff,le_div_iff₀ (tripCost_pos _)] at ht
  have hs := siteRate_pos g.p (by linarith only [g.scale.size] : 0 < g.R) g.cover g.t
  have hp := tripRate_pos g.radius_pos.le g.pos
  have hd' : 2 ≤ tripRate g.radius g.a * b.density := by
    rw [mul_comm]; exact (div_le_iff₀ hp).mp hd.2.1
  exact joint_pair hτ (half_pos hs) hp hd.2.2
    (h.joint_unready hF g.scale hl hd.1.1 hz g.cover g.net ha hd.1.2 hτ ht.1)
    (h.joint_excess hF (by linarith only [hl,g.radius_floor]) hd.1.1 ha
      g.radius_pos.le g.pos g.rule hτ ht.1 ht.2 hd')

end Gate

theorem gate_exists (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ g : Gate, g.L = L ∧ g.a = η*g.count := by
  obtain ⟨p⟩ := pricing_exists
  obtain ⟨R,hR⟩ := outer_scale p
  have hr : 0 < R := by linarith only [hR.size]
  obtain ⟨w,hw⟩ := cover_exists hr.le
  obtain ⟨t,ht⟩ := probeNet_exists
  have ha := mul_pos hη (deficitRate_pos p hr)
  obtain ⟨B,hb⟩ := tripRule_exists p L (by linarith only [hr] : 0 ≤ R+1) ha
  exact ⟨⟨p,R,L,w,t,_,B,hR,hw,ht,ha,hb⟩,rfl,rfl⟩

end CoulombBEC
