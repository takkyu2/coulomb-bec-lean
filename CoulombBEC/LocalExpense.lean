module

public import CoulombBEC.GridSymmetry
public import CoulombBEC.FreeNormalization

/-!
# Transport of the joint entropy budget to arbitrary endpoint windows
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ E : ℝ} {F : FieldFn b.N} {f : Amp b.N}

theorem sum_homogeneous {A : Type} [Fintype A] [AddCommGroup A] {N : ℕ}
    (G : (Fin N → A) → Fin N → ℝ) (h : ∀ z a, G (z + fun _ ↦ a) = G z) (w : A → ℝ) :
    (𝔼 z, ∑ i, w (z i) * G z i) = (𝔼 a, w a) * 𝔼 z, ∑ i, G z i := by
  rw [avg_sum,avg_sum,mul_sum]
  exact sum_congr rfl fun i _ ↦
    homogeneous_avg i (fun z ↦ G z i) (fun z a ↦ congrFun (h z a) i) w

theorem Ground.local_expense (h : Ground b f) (hF : RealWave F f) (hl : 1 < b.side/2)
    (hd : 1 ≤ b.density) (hτ : 0 < τ) (ht : τ ≤ 1) :
    ∀ᶠ j in refinements b τ (form b.side f) F, ∀ ζ : j.Track → ℝ, (∀ x, |ζ x| ≤ 1) →
      (𝔼 x, j.single x * ζ x) = 0 → ∀ w : j.Vertex → ℝ, (∀ a, 0 ≤ w a) →
      (𝔼 z, ∑ i, w (z i) * j.expense (form b.side f) ζ z i) ≤
        entropyPrice * τ * (b.volume * 𝔼 a, w a) := by
  let E := form b.side f
  filter_upwards [grid_ready b τ E F,h.global_expense hF hl hd hτ ht]
    with j hj hg ζ hz h0 w hw
  have hs (z a) : j.expense E ζ (z + fun _ ↦ a) = j.expense E ζ z := by
    funext i
    rw [PathGrid.expense,hj.1.1.row_shift]
    rfl
  rw [sum_homogeneous (j.expense E ζ) hs w]
  exact (mul_le_mul_of_nonneg_left (hg ζ hz h0)
    (Finset.expect_nonneg fun a _ ↦ hw a)).trans_eq (by ring)

variable {j : PathGrid b τ}

theorem PathGrid.Valid.charge_local (h : j.Valid E) (w : j.Vertex → ℝ) :
    (𝔼 z, ∑ i, w (z i) * j.atEnd E z) =
      (𝔼 a, w a) * (b.N:ℝ) * 𝔼 y, j.weight E y := by
  have hs (z a) : j.atEnd E (z + fun _ ↦ a) = j.atEnd E z := by
    rw [PathGrid.atEnd,h.row_shift]
    rfl
  rw [sum_homogeneous (fun z _ ↦ j.atEnd E z) (fun z a ↦ funext fun _ ↦ hs z a)]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_expect,j.total_end,
    mul_assoc]

end CoulombBEC
