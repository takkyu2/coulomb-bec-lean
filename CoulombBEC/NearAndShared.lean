module

public import CoulombBEC.SitePayment

/-!
# The near strip pays only order 1/d and a true collision pays at most three levels per hit
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Crossing

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {n m : ℕ} [NeZero n] [NeZero m]
  {g : Gate} {Y : j.Point} {l : Fin b.N → ℕ} {x y : j.Tracks}
  (C D : j.Crossing g Y n m) (d f : Detour n m)

variable {r : (C.seats d).Pick} {s : (D.seats f).Pick}
  (h : (C.seats d).Ranked r l) (k : (D.seats f).Ranked s l)

open scoped Classical in
def billed :=
  1 ≤ (1+g.fringe)^2 * (C.route d).score (D.route f)

theorem near_billed {i : Fin b.N}
    (hi : i ∈ (C.duo D d f h k).strip (C.route d) (D.route f) l g.fringe) :
    C.billed D d f := by
  obtain ⟨hi,hv⟩ := Pairing.mem_strip.mp hi
  have hh : 0 < l i ∧ l i ≤ m+1 :=
    (mem_union.mp hi).elim (h.bounds i) (k.bounds i)
  have he := (C.route d).score_cover (D.route f) (s:={l i}) (l:=id)
    Function.injective_id.injOn (fun a ha ↦ by rw [mem_singleton] at ha; exact ha ▸ hh.2)
  rw [sum_singleton,id_eq] at he
  have hn := (C.route d).sep_nn (D.route f) (l i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [decay,← mul_div_assoc,mul_one,one_le_div (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hv]) _

theorem nearby_tally (hτ : 0 < τ) (p : j.Path) :
    (∑ i ∈ (C.duo D d f h k).strip (C.route d) (D.route f) l g.fringe,
      (C.duo D d f h k).tariff g.t (g.pathRate τ) p i) ≤
      flag (C.billed D d f) * (10 * C.payment D d f p (C.nearSet D d f)) := by
  by_cases hb : C.billed D d f
  · rw [flag,ite_eq_left hb,one_mul]
    refine C.tariff_bound D d f h k hτ p (Pairing.strip_sub ..) ?_
    intro i hi
    obtain ⟨hi,hv⟩ := Pairing.mem_strip.mp hi
    have hh : 0 < l i ∧ l i ≤ m+1 :=
      (mem_union.mp hi).elim (h.bounds i) (k.bounds i)
    by_cases he : l i = m+1
    · exact .inl he
    let v : Fin m := ⟨l i-1,by omega⟩
    have hu : l i = v.val+1 := by dsimp [v]; omega
    exact Or.inr ⟨v,(Curve.mem_band ..).mpr (by rwa [← hu]),hu⟩
  have hu : (C.duo D d f h k).strip (C.route d) (D.route f) l g.fringe = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hi ↦ hb (C.near_billed D d f h k hi)
  rw [hu,sum_empty,flag,ite_eq_right hb,zero_mul]

def impact (p : j.Path) (H : Finset (Fin m)) :=
  if C.tag ≠ D.tag ∧ H = ∅ then 0
  else 10 * C.payment D d f p (insert (Seats.finalSlot m) (Seats.enlarged H))

theorem impact_nn (hτ : 0 < τ) (p : j.Path) (H : Finset (Fin m)) :
    0 ≤ C.impact D d f p H := by
  rw [impact]
  split
  · exact le_rfl
  exact mul_nonneg (by norm_num) (C.payment_nn D d f hτ _ _)

theorem shared_tally (hτ : 0 < τ) (p : j.Path) :
    (∑ i ∈ (C.duo D d f h k).one.affected (C.duo D d f h k).two,
      (C.duo D d f h k).tariff g.t (g.pathRate τ) p i) ≤
      C.impact D d f p ((C.seats d).hits (D.seats f) r s) := by
  let I := ((C.seats d).relay r).affected ((D.seats f).relay s)
  change (∑ i ∈ I, _) ≤ _
  rw [impact]
  split <;> rename_i e
  · have he : I = ∅ := (C.aligned D d f).immaterial e.1 e.2
    rw [he,sum_empty]
  have hi : I ⊆ ((C.seats d).relay r).labels :=
    fun i hi ↦ (Relay.affected_iff .. |>.mp hi).1
  refine C.tariff_bound D d f h k hτ p (hi.trans subset_union_left) ?_
  intro i he
  rcases Seats.cases_label (hi he) with rfl|⟨v,rfl⟩
  · exact .inl h.tag
  refine .inr ⟨v,?_,h.chosen v⟩
  rcases (C.aligned D d f).accounted he with hv|hv
  · unfold Seats.mandatory at hv
    split at hv
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp hv))
    exact (notMem_empty v hv).elim
  exact mem_insert_of_mem hv

end PathGrid.Crossing

end CoulombBEC
