module

public import CoulombBEC.WaveSize
public import CoulombBEC.MovingField
public import CoulombBEC.MeanNorms
public import CoulombBEC.StrongProduct

/-!
# The tagged L² norm normalized by the physical volume
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

abbrev Vec (b : Box) := Fin b.N → FieldFn b.N

def len (b : Box) (p : Vec b) := √b.density * rms (fun i ↦ waveSize (p i))
def Valid (b : Box) (p : Vec b) := ∀ i, MemLp (p i) 2 volume

theorem len_nn (b : Box) (p : Vec b) : 0 ≤ len b p :=
  mul_nonneg (sqrt_nonneg _) (rms_nn _)

theorem len_sq (b : Box) (p : Vec b) :
    len b p ^ 2 = (∑ i, normSq (p i)) / b.volume := by
  rw [len,mul_pow,sq_sqrt b.density_pos.le,rms_sq,expect_eq_sum_div_card,
    card_univ,Fintype.card_fin,Box.density]
  simp only [waveSize_sq]
  have := b.num_pos
  field_simp

theorem len_sub {p q : Vec b} (hp : Valid b p) (hq : Valid b q) :
    len b (p-q) ≤ len b p + len b q := by
  rw [len,len,len,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply le_trans _ (rms_add _ _)
  apply sqrt_le_sqrt
  refine expect_le_expect fun i _ ↦ pow_le_pow_left₀ (waveSize_nn _) ?_ _
  rw [Pi.add_apply,Pi.sub_apply,waveSize_eq ((hp i).sub (hq i)),(hp i).toLp_sub (hq i),
    waveSize_eq (hp i),waveSize_eq (hq i)]
  exact norm_sub_le ..

theorem len_add {p q : Vec b} (hp : Valid b p) (hq : Valid b q) :
    len b (p+q) ≤ len b p + len b q := by
  rw [len,len,len,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply le_trans _ (rms_add _ _)
  apply sqrt_le_sqrt
  refine expect_le_expect fun i _ ↦ pow_le_pow_left₀ (waveSize_nn _) ?_ _
  rw [Pi.add_apply,Pi.add_apply,waveSize_eq ((hp i).add (hq i)),(hp i).toLp_add (hq i),
    waveSize_eq (hp i),waveSize_eq (hq i)]
  exact norm_add_le ..

@[simp] theorem len_zero (b : Box) : len b 0 = 0 := by
  simp [len,rms]

end Walk

end CoulombBEC
