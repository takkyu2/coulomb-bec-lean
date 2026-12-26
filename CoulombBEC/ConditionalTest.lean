module

public import CoulombBEC.FourWeights

/-!
# Taking an upper envelope before integration, so the reverse test stays arbitrary
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    {L K L' K' : Finset I}
    {P P' D Z : (I → A) → ℝ} {c : ℝ}

theorem SquareBound.transfer (h : SquareBound L L' K K' D P P' Z c)
    (W : (I → A) → (I → A) → (I → A) → ℝ)
    (B : (I → A) → ℝ) (hb : ∀ u, 0 ≤ B u)
    (hw : ∀ x y z u, D x ≠ 0 → P y ≠ 0 → P' z ≠ 0 → Z u ≠ 0 →
      (∀ i ∈ K ∪ K', u i = patch K z y i) → exp c * W x y z ≤ B u) :
    (𝔼 x, D x * pairInsert L L' D P P' W x) ≤ 𝔼 u, B u * Z u := by
  classical
  let valid := fun (u : I → A) (p : (I → A) × (I → A) × (I → A)) ↦
    D p.1 ≠ 0 ∧ P p.2.1 ≠ 0 ∧ P' p.2.2 ≠ 0 ∧
      ∀ i ∈ K ∪ K', u i = patch K p.2.2 p.2.1 i
  let F := fun u p ↦ if valid u p then max 0 (W p.1 p.2.1 p.2.2) else 0
  let q := fun u ↦ univ.sup' univ_nonempty (F u)
  have hq (u) : 0 ≤ q u := by
    obtain ⟨p,_,he⟩ := exists_mem_eq_sup' univ_nonempty (F u)
    unfold q
    rw [he]
    unfold F
    split
    · exact le_max_left ..
    exact le_rfl
  have hu : Uses (K ∪ K') q := by
    intro u v he
    have hh : F u = F v := by
      funext p
      have hv : valid u p ↔ valid v p := by
        unfold valid
        exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
          forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [he i hi]
      simp only [F,hv]
    unfold q
    rw [hh]
  have ha (x y z) (hx : D x ≠ 0) (hy : P y ≠ 0) (hz : P' z ≠ 0) :
      W x y z ≤ q (patch K z y) := by
    have hv : valid (patch K z y) (x,y,z) := ⟨hx,hy,hz,fun _ _ ↦ rfl⟩
    refine le_trans ?_ (le_sup' (F (patch K z y)) (mem_univ (x,y,z)))
    simp only [F,ite_eq_left hv,le_max_iff,le_refl,or_true]
  refine (h.average q hq hu W ha).trans ?_
  rw [mul_expect]
  apply expect_le_expect
  intro u _
  by_cases hz : Z u = 0
  · simp [hz]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (h.end_nn u)
  obtain ⟨p,_,he⟩ := exists_mem_eq_sup' univ_nonempty (F u)
  unfold q
  rw [he]
  unfold F
  split
  · next hv =>
      rw [mul_max_of_nonneg _ _ (exp_pos _).le, mul_zero]
      exact max_le (hb u) (hw _ _ _ _ hv.1 hv.2.1 hv.2.2.1 hz hv.2.2.2)
  simpa using hb u

end CoulombBEC
