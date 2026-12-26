module

public import CoulombBEC.PathInfluence
public import CoulombBEC.PairSpectators
public import CoulombBEC.FlowEntry

/-!
# Distance gain for the differentiated displacement, including both spectators
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {k l : Fin b.N} {e : Fin b.N × Fin b.N}

namespace SmallBand
variable (h : SmallBand b.side R ε p)
include h

theorem contact_change (hp : p ≠ 0) (ha : Isolated b.side (ε/2) i j X)
    (hn : k ≠ l) (hs : sep b.side k l X < sep b.side i j X)
    (a : Axis b.N) (c : Three) :
    ‖pD b.side (k,c) (closeFlow b R ε p (i,j) a) X -
      pD b.side (l,c) (closeFlow b R ε p (i,j) a) X‖ ≤
      192 * flowScale b p * influence b.side X (i,j) k * sep b.side k l X := by
  have hk := ha.closer hn hs
  have hl := ha.closer hn.symm (by rw [sep_swap b.side k l X]; exact hs)
  let y := liftPair b.side l k X
  have hy : ‖y‖ = sep b.side k l X := by
    rw [show y = liftPair b.side l k X from rfl,liftPair,lift_norm b.side_pos,
      ← sep,sep_swap b.side k l X]
  let U := closeFlow b R ε p (i,j) a
  have hu : BoxSmooth b.side U := h.flow_smooth _ _
  have ht := (hu.p (k,c)).sub (hu.p (l,c))
  have he : site (labelStep b.side X k y 1) k = site (labelStep b.side X k y 1) l := by
    rw [labelStep_fixed _ _ hn.symm]
    exact labelStep_target b.side_pos X k l
  have hm (t) (ht : t ∈ Set.Ico (0:ℝ) 1) (m : Three) :
      ‖pD b.side (k,m) (pD b.side (k,c) U - pD b.side (l,c) U) (labelStep b.side X k y t)‖ ≤
      2 * (flowScale b p * (32 * influence b.side X (i,j) k)) := by
    rw [(hu.p (k,c)).p_sub (hu.p (l,c)) b.side_pos,Pi.sub_apply,two_mul]
    have hd (w : Fin b.N) := (h.second_entry hp ha.ne (labelStep b.side X k y t)
      a (w,c) (k,m)).trans (mul_le_mul_of_nonneg_left
        (ha.step_influence hk (hy.le.trans hs.le) ht) (flowScale_pos b hp).le)
    exact (norm_sub_le _ _).trans (add_le_add (hd k) (hd l))
  have hb := ht.step_bound b.side_pos X k y hm
  have hz : pD b.side (k,c) U (labelStep b.side X k y 1) =
      pD b.side (l,c) U (labelStep b.side X k y 1) :=
    flow_at_contact R ε p hk hl he a c
  rw [Pi.sub_apply,hz,sub_self,zero_sub,norm_neg,Pi.sub_apply,hy] at hb
  exact hb.trans_eq (by ring)

theorem first_difference (hp : p ≠ 0) (he : e ∈ nearSet b.side (ε/2) R X)
    (hn : k ≠ l) (a : Axis b.N) (c : Three) :
    ‖pD b.side (k,c) (closeFlow b R ε p e a) X -
      pD b.side (l,c) (closeFlow b R ε p e a) X‖ ≤
      192 * flowScale b p * (influence b.side X e k + influence b.side X e l) *
        sep b.side k l X := by
  obtain ⟨i,j⟩ := e
  have hs := (nearSet_family _ _ _ _ _ he).1
  have hu := (flowScale_pos b hp).le
  have hk := influence_nn b.side_pos X (i,j) k
  have hl := influence_nn b.side_pos X (i,j) l
  have ht := sep_nn b.side_pos k l X
  rcases lt_or_ge (sep b.side k l X) (sep b.side i j X) with hd|hd
  · exact (h.contact_change hp hs hn hd a c).trans (by gcongr; exact le_add_of_nonneg_right hl)
  refine (norm_sub_le _ _).trans ((add_le_add (h.first_entry he a (k,c))
    (h.first_entry he a (l,c))).trans ?_)
  simp only [← add_mul,← mul_add]
  have hpos : 0 ≤ sep b.side i j X := hs.pos.le
  gcongr
  linarith

end SmallBand

end CoulombBEC
