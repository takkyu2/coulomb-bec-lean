module

public import CoulombBEC.OffDiagonalRow

/-!
# Second moment of the off-diagonal part using at most five labels
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {i : Fin b.N} {g : Site → ℝ}
    {s : Finset (Fin b.N)}

abbrev Neighbours (N : ℕ) := Fin N × Fin N

def neighbourTerm {N : ℕ} (i : Fin N) (g : Site → ℝ) (a : Neighbours N) (X : Torus N) :=
  g (relativeSite i a.1 X) * g (relativeSite i a.2 X)

theorem Ground.neighbour_estimate (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hi : Integrable g volume) (hg : ∀ y, 0 ≤ g y)
    (h2 : Integrable (fun y ↦ g y ^ 2) volume) (hs : i ∉ s)
    {a c : Neighbours b.N} (ha : a ∈ s.offDiag) (hc : c ∈ s.offDiag) :
    let w := rowWeight {a.1,a.2} (∫ y, g y) (∫ y, g y^2)
    Integrable (fun X ↦ neighbourTerm i g a X * neighbourTerm i g c X) (positionLaw F) ∧
      (∫ X, neighbourTerm i g a X * neighbourTerm i g c X ∂positionLaw F) ≤
        fiveMarginal * (w c.1 * w c.2) := by
  obtain ⟨ha₁,ha₂,hna⟩ := mem_offDiag.mp ha
  obtain ⟨hc₁,hc₂,hnc⟩ := mem_offDiag.mp hc
  have hz {x y} (hx : x ∈ s) (hy : y ∈ s) : i ∉ ({x,y} : Finset (Fin b.N)) := by
    simp [ne_of_mem_of_not_mem hx hs |>.symm,ne_of_mem_of_not_mem hy hs |>.symm]
  have ht {x y : Fin b.N} (hxy : x ≠ y) : ({x,y} : Finset _).card = 2 := by
    simp [hxy]
  have hm := h.double_product hl hd hF hi hg h2 (hz ha₁ ha₂) (hz hc₁ hc₂)
    ((ht hna).trans (ht hnc).symm)
  have he : ({a.1,a.2} ∪ {c.1,c.2} : Finset (Fin b.N)).card + 1 ≤ 5 := by
    have hh := card_union_le ({a.1,a.2} : Finset _) {c.1,c.2}
    rw [ht hna,ht hnc] at hh
    omega
  have hx := fiveMarginal_bound he
  simp only [prod_insert (notMem_singleton.mpr hna),prod_insert (notMem_singleton.mpr hnc),
    prod_singleton] at hm
  refine ⟨hm.1,hm.2.trans (mul_le_mul_of_nonneg_right hx (mul_nonneg ?_ ?_))⟩ <;>
    split <;> positivity

theorem Ground.off_moment (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hi : Integrable g volume) (hg : ∀ y, 0 ≤ g y)
    (h2 : Integrable (fun y ↦ g y ^ 2) volume) (hs : i ∉ s) :
    let U := fun X ↦ offSquare s (fun j ↦ g (relativeSite i j X))
    Integrable (fun X ↦ U X^2) (positionLaw F) ∧
    (∫ X, U X^2 ∂positionLaw F) ≤
      (s.card:ℝ)^2 * (fiveMarginal * (2*(∫ y, g y^2) + s.card * (∫ y, g y)^2)^2) := by
  have hb : 0 ≤ ∫ y, g y^2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hn := fiveMarginal_nn
  have hu (a : Neighbours b.N) (ha : a ∈ s.offDiag) :
      Integrable (fun X ↦ ∑ c ∈ s.offDiag, neighbourTerm i g a X * neighbourTerm i g c X)
        (positionLaw F) ∧
      (∫ X, ∑ c ∈ s.offDiag, neighbourTerm i g a X * neighbourTerm i g c X ∂positionLaw F) ≤
        fiveMarginal * (2*(∫ y, g y^2) + s.card * (∫ y, g y)^2)^2 := by
    have hx := integral_cap_sum (s := s.offDiag) (fun c hc ↦
      h.neighbour_estimate hl hd hF hi hg h2 hs ha hc)
    have ht : ({a.1,a.2} : Finset _).card = 2 := by simp [(mem_offDiag.mp ha).2.2]
    rw [← mul_sum] at hx
    exact ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_left (off_row ht hb _ s) hn)⟩
  have ht := integral_cap_sum hu
  rw [sum_const,nsmul_eq_mul] at ht
  have he (X) : (offSquare s (fun j ↦ g (relativeSite i j X)))^2 =
      ∑ a ∈ s.offDiag, ∑ c ∈ s.offDiag, neighbourTerm i g a X * neighbourTerm i g c X := by
    rw [offSquare,sq,sum_mul]
    simp only [mul_sum,neighbourTerm]
  have hc : (s.offDiag.card:ℝ) ≤ (s.card:ℝ)^2 := by
    exact_mod_cast (show s.offDiag.card ≤ s.card^2 by rw [offDiag_card,sq];omega)
  dsimp only
  simp_rw [he]
  exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

end CoulombBEC
