module

public import CoulombBEC.ConditionalPath

/-!
# Exact translation covariance at finite space, time and core resolution
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A : Type} [AddCommGroup A] {N n : ℕ} {m : ℕ+} {b : Box} {τ E : ℝ}

theorem fixed_origin (x : Fin N → Fin n → A) (z : Fin N → A) (a : A) (t : Fin (n+1)) :
    bringHome (z + fun _ ↦ a) x t = bringHome z x t + fun _ ↦ a := by
  funext i
  simp only [home_eq,Pi.add_apply,add_assoc]

theorem cap_shift (b : Box) (ρ : ℝ) (z : Sites b.N m) (a : Cell m.val) :
    cappedEnergy b ρ (meshConfig (z + fun _ ↦ a)) = cappedEnergy b ρ (meshConfig z) := by
  have he (i j : Fin b.N) : relativeSite i j (meshConfig (z + fun _ ↦ a)) =
      relativeSite i j (meshConfig z) := by
    change meshSite (z i + a) - meshSite (z j + a) = meshSite (z i) - meshSite (z j)
    rw [map_add,map_add,add_sub_add_right_eq_sub]
  simp only [cappedEnergy,pairPotential,he]

theorem PathGrid.Valid.row_shift {j : PathGrid b τ} (h : j.Valid E)
    (z : j.Point) (a : j.Vertex) : j.row E (z + fun _ ↦ a) = j.row E z := by
  funext x
  unfold row weight ensemble bridgeChain
  rw [bridge_factor,bridge_factor]
  simp only [fixed_origin,h.1.homogeneous,gridWeight,capWeight,cap_shift,grid_free_formula,
    Pi.add_apply,add_sub_add_right_eq_sub]

theorem homogeneous_avg [Fintype A] (i : Fin N) (G : (Fin N → A) → ℝ)
    (h : ∀ z a, G (z + fun _ ↦ a) = G z) (w : A → ℝ) :
    (𝔼 z, w (z i) * G z) = (𝔼 a, w a) * 𝔼 z, G z := by
  have ht (a : A) : (𝔼 z, w (z i) * G z) =
      𝔼 z, w (z i + a) * G z := by
    symm
    refine Fintype.expect_equiv (Equiv.addRight (fun _ : Fin N ↦ a)) _ _ fun z ↦ ?_
    change _ = w (z i + a) * G (z + fun _ ↦ a)
    rw [h]
  have hz (z : Fin N → A) : (𝔼 a, w (z i + a)) = 𝔼 a, w a :=
    Fintype.expect_equiv (Equiv.addLeft (z i)) _ _ (fun _ ↦ rfl)
  calc
    _ = 𝔼 _a : A, 𝔼 z, w (z i) * G z := by simp
    _ = 𝔼 a, 𝔼 z, w (z i + a) * G z := expect_congr rfl (fun a _ ↦ ht a)
    _ = _ := by
      rw [Finset.expect_comm,mul_expect]
      refine expect_congr rfl fun z _ ↦ ?_
      rw [← expect_mul,hz]

end CoulombBEC
