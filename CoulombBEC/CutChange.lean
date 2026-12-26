module

public import CoulombBEC.PhysicalChange
public import CoulombBEC.PotentialVanish

/-!
# Recapture the collision source by smooth annuli, without an interchange of volume limits
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {f g : Amp b.N} {R ε : ℝ}

def shellPotential (b : Box) (R ε : ℝ) : FieldFn b.N := fun X ↦
  (pairPotential b (centeredCore b.side R) X:ℂ) - (pairPotential b (centeredCore b.side ε) X:ℂ)

theorem shell_real (b : Box) (R ε : ℝ) (X : Torus b.N) :
    conj (shellPotential b R ε X) = shellPotential b R ε X := by
  simp only [shellPotential,map_sub,Complex.conj_ofReal]

theorem shell_element {F G : FieldFn b.N} (hr : 0 < R) (hs : R < b.side/2)
    (hf : Regular b.side f) (ha : RealWave F f) (hg : MemLp G 2 volume) :
    Tendsto (fun ε ↦ wavePair G (shellPotential b R ε * F)) (𝓝[>] 0)
      (𝓝 (wavePair G (potentialAct b (centeredCore b.side R) F))) := by
  have hh := (matrix_vanish hf ha hg).const_sub
    (wavePair G (potentialAct b (centeredCore b.side R) F))
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards [small_condition b hr hs] with ε he
  rw [← wavePair_sub hg ((short_kernel hr hs).act hf ha)
    ((short_kernel he.1 he.2.2).act hf ha)]
  congr 1
  funext X
  simp only [Pi.mul_apply,shellPotential,potentialAct,sub_mul]

theorem shell_left {F G : FieldFn b.N} (hr : 0 < R) (hs : R < b.side/2)
    (hf : Regular b.side f) (ha : RealWave F f) (hg : MemLp G 2 volume) :
    Tendsto (fun ε ↦ wavePair (shellPotential b R ε * F) G) (𝓝[>] 0)
      (𝓝 (wavePair (potentialAct b (centeredCore b.side R) F) G)) := by
  simp only [wavePair_symm G]
  exact (shell_element hr hs hf ha hg).star

namespace WaveFrame

variable (A : WaveFrame b.side f) (B : WaveFrame b.side g)

theorem change_limit (hr : 0 < R) (hs : R < b.side/2)
    (hf : Regular b.side f) (hg : Regular b.side g) (p : Wave) :
    Tendsto (fun ε ↦ A.changeValue B p (shellPotential b R ε * B.val)
      (shellPotential b R ε * A.val) (gap b f g)) (𝓝[>] 0)
        (𝓝 (radialSource b R p f g:ℂ)) := by
  rw [A.physical_change B hr hs hf hg p]
  exact (((shell_left hr hs hg B.base (A.stress_total p).lp).sub
    (shell_element hr hs hf A.base (B.stress_total (-p)).lp)).const_mul _).add
      (((shell_left hr hs hg B.base (A.jet_total p).lp).add
        (shell_element hr hs hf A.base (B.jet_total (-p)).lp)).const_mul _)

end WaveFrame

end CoulombBEC
