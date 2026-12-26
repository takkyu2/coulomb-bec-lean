module

public import CoulombBEC.AdmissibleEnds

/-!
# Neighbors of a contact are still near the other path
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

open Curve

variable {b : Box} {τ D T : ℝ} {m : ℕ} {P Q : Curve b D m}
  {s t : Finset (Fin b.N)} {j : PathGrid b τ} {o u : j.Point}

variable {I S U : Finset (Fin b.N)} {L : ℝ} {C : Fin b.N → ℝ}

variable {X : j.Pairing} {l : Fin b.N → ℕ}

namespace Pairing

theorem along_distance (h : P.Together Q) {i k : ℕ}
    (hi : i ≤ m+1) (hk : k ≤ m+1) {x y : Site}
    (hx : spatial b (P.loc i) x ≤ D ∨ spatial b (Q.loc i) x ≤ D)
    (hy : spatial b (P.loc k) y ≤ D ∨ spatial b (Q.loc k) y ≤ D) :
    (Nat.dist i k:ℝ) ≤ 2*D+spatial b x y := by
  have he (a c : Site) (hd : (Nat.dist i k:ℝ) ≤ spatial b a c)
      (ha : spatial b a x ≤ D) (hc : spatial b c y ≤ D) :
      (Nat.dist i k:ℝ) ≤ 2*D+spatial b x y := by
    linarith only [hd,ha,hc,spatial.shift b a c x y]
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact he _ _ (P.lower _ _ hi hk) hx hy
  · exact he _ _ (h _ _ hi hk) hx hy
  · exact he _ _ (h.rev _ _ hi hk) hx hy
  exact he _ _ (Q.lower _ _ hi hk) hx hy

theorem Routed.neighbors (h : X.Routed P Q l) (he : X.Allowed o) (T : ℝ) :
    j.Neighbors X.labels o (X.strip P Q l (widthCut D T)) (X.strip P Q l (widthNear D T)) T := by
  intro i hi k hk hv
  obtain ⟨hi,hi'⟩ := mem_strip.mp hi
  obtain ⟨p,hp,ha,ha'⟩ := h.position he hi
  obtain ⟨q,hq,hb,hb'⟩ := h.position he hk
  have hd := P.pace
  have hu : (Nat.dist q p:ℝ) ≤ 2*D+2+2*T := by
    rw [Nat.dist_comm]
    have hs : spatial b (j.location o i) (j.location o k) ≤ 2+2*T := hv.spatial
    linarith only [along_distance h.along hp hq ha hb,hs]
  refine mem_strip.mpr ⟨hk,?_⟩
  unfold widthNear
  linarith only [(abs_le.mp ha').1,(abs_le.mp hb').2,P.sep_lip Q hq hp,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*D by positivity),hi']

end Pairing

end PathGrid

end CoulombBEC
