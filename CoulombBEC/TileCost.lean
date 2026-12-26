module

public import CoulombBEC.TileReveal

/-!
# Uniform conditional control of each factor

Adapted from https://github.com/takkyu2/cubic-bose-hubbard-bec-lean
(BH/ChoicesOfPaths.lean, commit 7a1e0cbc6633c42036516b65c4211b0ca1f0aad2,
blob 39189a8a4f819821d2c433f6269b2048c65e4f12; Apache License 2.0, see LICENSE).
Modified for square inverse distance on the periodic continuum grid.
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

variable {w n i j v : ℕ} {z : Floor n} {G : Score w n} {a b : ℝ} {f : Draw w → ℝ}

variable {R S : ℕ → ℝ} {H : Score w n} {r : ℝ}

structure Quote (i : ℕ) (R : ℕ → ℝ) (G : Score w n) : Prop extends Local i G where
  nn : ∀ Y z, 0 ≤ G Y z
  after : ∀ {j v}, v ≤ j → j ≤ i → ∀ (f : Draw w → ℝ) (z : Floor n),
    (∀ Y, 0 ≤ f Y) → Behind j f →
    uniform (fun Y => f Y * fixAt v z G Y) ≤ R (i-j) * uniform f
  prior : ∀ {j v}, j ≤ v → i+1 ≤ j → v ≤ w → w ≤ n →
    ∀ (f : Draw w → ℝ) (z : Floor n), (∀ Y, 0 ≤ f Y) → Ahead j f →
    uniform (fun Y => f Y * fixAt v z G Y) ≤ R (j-(i+1)) * uniform f

theorem Budget.quote [NeZero n] (hG : Budget i a b G) (hi : i ≤ w) (hn : w ≤ n) :
    Quote i (rate a b) G where
  toLocal := hG.toLocal
  nn := hG.nn
  after hv hj f z hf he := by
    apply hG.disperse z _ hf
    intro k hk
    obtain ⟨p,hp,hs,hk⟩ := fresh hi hk
    exact ⟨p,hk,hs.trans (hi.trans hn),he p hp,Or.inl ⟨hs,hv.trans hp⟩⟩
  prior hv hj hw hn f z hf he := by
    apply hG.disperse z _ hf
    intro k hk
    obtain ⟨p,hp,hs,hk⟩ := fresh (hv.trans hw) hk
    exact ⟨p,hk,hs.trans (hv.trans (hw.trans hn)),he p hs,Or.inr ⟨hp,hs.trans hv⟩⟩
theorem Quote.scale (h : Quote i R G) (hr : 0 ≤ r) :
    Quote i (fun d => r*R d) (fun Y z => r*G Y z) where
  early p hp Y u z := by rw [h.early p hp]
  late p hp Y u z := by rw [h.late p hp]
  nn Y z := mul_nonneg hr (h.nn Y z)
  after hv hj f z hf he := by
    simpa only [fixAt,mul_left_comm _ r,uniform_scale,mul_assoc] using
      mul_le_mul_of_nonneg_left (h.after hv hj f z hf he) hr
  prior hv hj hw hn f z hf he := by
    simpa only [fixAt,mul_left_comm _ r,uniform_scale,mul_assoc] using
      mul_le_mul_of_nonneg_left (h.prior hv hj hw hn f z hf he) hr

end Sway

end CoulombBEC
