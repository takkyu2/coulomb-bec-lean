module

public import CoulombBEC.CompressionLead

/-!
# The angular divergence of the antisymmetric circulation tensor
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

def skewLead (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) (a : Three) (X : Torus N) :=
  let u := pairArgument ℓ p i j X
  let y := pairCoord ℓ i j a X
  let g := bandGreen ℓ R ε i j X
  3*u^2*y*g^5 - energy ℓ p*y*g^3

namespace OpenShell
variable (h : OpenShell ℓ R ε i j X)
include h

theorem curl_axis (p : Wave) (a c : Three) :
    let u := pairArgument ℓ p i j X
    let g := bandGreen ℓ R ε i j X
    let y (b) := pairCoord ℓ i j b X
    let k := waveCoord ℓ p
    axisD ℓ (i,c) (curlProfile ℓ R ε p i j a c) X =
      (k a - (if a=c then k c else 0))*(u*g^3) +
        k c*y c*(k a*g^3 + 3*u*y a*g^5) - k c^2*(y a*g^3) - y c^2*(3*u*k a*g^5) := by
  have hg := h.G (i,c)
  have ht := ((h.Y (i,c) c).scale (waveCoord ℓ p a)).add
    ((h.Y (i,c) a).scale (-waveCoord ℓ p c))
  have hd := ((ht.mul (h.angle (i,c) p)).mul ((hg.mul hg).mul hg)).eq
  refine hd.trans ?_
  by_cases he : a = c <;> simp [he,pairSign,h.ne] <;> ring

theorem curl_div (p : Wave) (a : Three) :
    ∑ c : Three, axisD ℓ (i,c) (curlProfile ℓ R ε p i j a c) X = skewLead ℓ R ε p i j a X := by
  let u := pairArgument ℓ p i j X
  let g := bandGreen ℓ R ε i j X
  let y (b) := pairCoord ℓ i j b X
  let k := waveCoord ℓ p
  have ht : ∑ c, k c * y c = u := pairing p
  have hn : (∑ c, y c ^ 2) * g^2 = 1 := h.normalize
  have hk : ∑ c, k c^2 = energy ℓ p := waveCoord_sq _ _
  rw [sum_congr rfl (fun c _ ↦ h.curl_axis p a c)]
  change ∑ c : Three, ((k a - (if a=c then k c else 0))*(u*g^3) +
    k c*y c*(k a*g^3 + 3*u*y a*g^5) - k c^2*(y a*g^3) - y c^2*(3*u*k a*g^5)) =
      3*u^2*y a*g^5 - energy ℓ p*y a*g^3
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,sum_ite_eq,mem_univ,ite_true,ht,hk]
  push_cast
  linear_combination -3*u*k a*g^3*hn

end OpenShell

end CoulombBEC
