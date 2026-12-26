module

public import CoulombBEC.MixedIdentity

/-!
# Polarization of the quotient identity for logarithmic derivatives
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {L : ShiftLine N} {F G H P Q S Z Y : FieldFn N}

def ratioProd (F G H : FieldFn N) : FieldFn N := fun x ↦ G x / F x * H x

theorem ratioProd_swap (F G H : FieldFn N) : ratioProd F G H = ratioProd F H G := by
  funext x
  unfold ratioProd
  ring

theorem ratioProd_add (F G H Z : FieldFn N) :
    ratioProd F (G+H) Z = ratioProd F G Z + ratioProd F H Z := by
  funext x
  simp only [ratioProd,Pi.add_apply,add_div,add_mul]

theorem ratioProd_sq (F G H : FieldFn N) : ratioProd F (G+H) (G+H) =
    (ratioProd F G G + ratioProd F G H) + (ratioProd F G H + ratioProd F H H) := by
  funext x
  simp only [ratioProd,Pi.add_apply]
  ring

theorem wavePair_left_add (hf : MemLp F 2 volume) (hg : MemLp G 2 volume)
    (hh : MemLp H 2 volume) : wavePair (F+G) H = wavePair F H + wavePair G H := by
  erw [wavePair_symm,wavePair_add hh hf hg,map_add,← wavePair_symm,← wavePair_symm]

theorem wavePair_right_add (hf : MemLp F 2 volume) (hg : MemLp G 2 volume)
    (hh : MemLp H 2 volume) : wavePair H (F+G) = wavePair H F + wavePair H G :=
  wavePair_add hh hf hg

theorem Derivative.plus (hg : Derivative L G Q) (hh : Derivative L H S) :
    Derivative L (G+H) (Q+S) := by
  simpa only [one_mul,Pi.add_def] using hg.shear hh 1

theorem Transverse.plus (hg : Transverse F G) (hh : Transverse F H) :
    Transverse F (G+H) := by
  refine ⟨hg.f,hg.g.add hh.g,hg.nz,hg.re,?_⟩
  filter_upwards [hg.im,hh.im] with X hx hy
  rw [Pi.add_apply,map_add,hx,hy,neg_add]

theorem Transverse.polarized (hg : Transverse F G) (hh : Transverse F H)
    (hf : Derivative L F P) (hq : Derivative L G Q) (hs : Derivative L H S)
    (hz : Derivative L Z Y) (hp : ∀ᵐ x, conj (P x) = -P x)
    (hgg : MemLp (ratioProd F G G) 2 volume) (hhh : MemLp (ratioProd F H H) 2 volume)
    (hgh : MemLp (ratioProd F G H) 2 volume)
    (hgp : MemLp (ratioProd F G P) 2 volume) (hhp : MemLp (ratioProd F H P) 2 volume)
    (hgz : MemLp (ratioProd F G Z) 2 volume) (hhz : MemLp (ratioProd F H Z) 2 volume)
    (hpz : MemLp (ratioProd F P Z) 2 volume) :
    wavePair (relativeGrad F Z P Y) (ratioProd F G H) =
      -(wavePair (ratioProd F G Z) S + wavePair (ratioProd F H Z) Q) := by
  have hxx : MemLp (ratioProd F (G+H) (G+H)) 2 volume := by
    rw [ratioProd_sq]
    exact (hgg.add hgh).add (hgh.add hhh)
  have hxp : MemLp (ratioProd F (G+H) P) 2 volume := by rw [ratioProd_add]; exact hgp.add hhp
  have hxz : MemLp (ratioProd F (G+H) Z) 2 volume := by rw [ratioProd_add]; exact hgz.add hhz
  have hr : MemLp (relativeGrad F Z P Y) 2 volume := hz.2.lim.sub hpz
  have hx : wavePair (relativeGrad F Z P Y) (ratioProd F (G+H) (G+H)) =
      -2 * wavePair (ratioProd F (G+H) Z) (Q+S) :=
    (hg.plus hh).relative_ibp hf (hq.plus hs) hz hxx hxp hxz hpz hp
  rw [ratioProd_sq,ratioProd_add,wavePair_right_add (hgg.add hgh) (hgh.add hhh) hr,
    wavePair_right_add hgg hgh hr,wavePair_right_add hgh hhh hr,
    wavePair_left_add hgz hhz (hq.2.lim.add hs.2.lim),
    wavePair_right_add hq.2.lim hs.2.lim hgz,wavePair_right_add hq.2.lim hs.2.lim hhz] at hx
  unfold ratioProd at *
  linear_combination hx / 2 - (hg.relative_ibp hf hq hz hgg hgp hgz hpz hp) / 2 -
    (hh.relative_ibp hf hs hz hhh hhp hhz hpz hp) / 2

end CoulombBEC
