module

public import CoulombBEC.FlowMatrix
public import CoulombBEC.CloseControl

/-!
# Uniform jets through removal of the inner Coulomb cutoff
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {δ R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}

open scoped Classical

def defaultJet (b : Box) : StrainJet b.side b.N :=
  vectorJet b.side_pos (fun _ ↦ 0) (fun _ ↦ BoxSmooth.const _ _)

def flowJet (b : Box) (δ : ℝ) (p : Wave) (ε : ℝ) :=
  if h : SmallBand b.side δ ε p then closeJet b δ ε p h else defaultJet b

theorem flowJet_eq (h : SmallBand b.side δ ε p) : flowJet b δ p ε = closeJet b δ ε p h :=
  dite_eq_left h

structure ShortMode (ℓ R : ℝ) (p : Wave) : Prop where
  pos : 0 < R
  strict : R < ℓ/8
  phase : R * radius ℓ p ≤ 1

namespace ShortMode
variable {ℓ : ℝ}

theorem smaller (h : ShortMode ℓ R p) (hδ : 0 < δ) (hs : δ ≤ R) : ShortMode ℓ δ p :=
  ⟨hδ,hs.trans_lt h.strict,(mul_le_mul_of_nonneg_right hs (radius_nonneg _ _)).trans h.phase⟩

theorem eventually (h : ShortMode ℓ δ p) : ∀ᶠ t in 𝓝[>] (0:ℝ), SmallBand ℓ δ t p := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.pos)] with t ht hs
  exact ⟨⟨ht,(le_of_lt hs),h.strict.le⟩,h.strict,h.phase⟩

theorem uniform (h : ShortMode b.side δ p) (hp : p ≠ 0) : UniformJet (flowJet b δ p) := by
  have hl := flowScale_pos b hp
  have hδ := h.pos
  constructor
  · intro a
    refine ⟨flowScale b p * 1536 * δ^2,by positivity,?_⟩
    filter_upwards [h.eventually] with ε he
    rw [flowJet_eq he]
    exact ⟨((closeJet b δ ε p he).first a a).val,fun X ↦ he.local_pairs.value hl.le X a⟩
  · intro a c
    refine ⟨flowScale b p * 1536 * δ,by positivity,?_⟩
    filter_upwards [h.eventually] with ε he
    rw [flowJet_eq he]
    exact ⟨((closeJet b δ ε p he).first a c).coeff,
      fun X ↦ he.local_pairs.first hl.le hδ.le X a c⟩
  intro a c k
  refine ⟨flowScale b p * 1536,by positivity,?_⟩
  filter_upwards [h.eventually] with ε he
  rw [flowJet_eq he]
  exact ⟨((closeJet b δ ε p he).second a c k).coeff,fun X ↦ he.local_pairs.second hl.le X a c k⟩

end ShortMode

end CoulombBEC
