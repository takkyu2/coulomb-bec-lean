module

public import Mathlib

/-!
# Minimal periodic detours, packed witnesses and restricted height codes

Adapted from https://github.com/takkyu2/cubic-bose-hubbard-bec-lean
(BH/ChoicesOfPaths.lean, commit 7a1e0cbc6633c42036516b65c4211b0ca1f0aad2,
blob 39189a8a4f819821d2c433f6269b2048c65e4f12; Apache License 2.0, see LICENSE).
Changed namespace, separation criterion and pair parameters. The law of
the fields and all probabilistic estimates are treated separately.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology

namespace CoulombBEC

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

def Near (r : ℕ) (i j : ZMod b) : Prop :=
  ∃ a : ℤ, |a| ≤ (r:ℤ) ∧ j = i + a

variable {r s : ℕ}

theorem near_self (r : ℕ) (i : ZMod b) : Near r i i := ⟨0,by simp,by simp⟩

theorem Near.rev (h : Near r i j) : Near r j i := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨-a,by simpa,?_⟩
  rw [Int.cast_neg,add_neg_cancel_right]

theorem Near.step (h : Near r i j) (h' : Near s j k) : Near (r+s) i k := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := h'
  exact ⟨a+c,by push_cast; exact (abs_add_le a c).trans (add_le_add ha hc),
    by rw [Int.cast_add,add_assoc]⟩

theorem Near.enlarge (h : Near r i j) (hr : r ≤ s) : Near s i j := by
  obtain ⟨a,ha,hj⟩ := h
  exact ⟨a,ha.trans (by exact_mod_cast hr),hj⟩

theorem next (i : ZMod b) : Near 1 i (i+1) := ⟨1,by simp,by simp⟩
theorem prev (i : ZMod b) : Near 1 i (i-1) := ⟨-1,by simp,by simp [sub_eq_add_neg]⟩

theorem near_one (h : Near 1 i j) : j = i ∨ j = i+1 ∨ j = i-1 := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [abs_le] at ha
  have : a = 0 ∨ a = 1 ∨ a = -1 := by omega
  rcases this with rfl|rfl|rfl <;> simp [sub_eq_add_neg]

def hood (i : ZMod b) (r : ℕ) : Finset (ZMod b) :=
  (Icc (-(r:ℤ)) (r:ℤ)).image (fun a : ℤ => i+a)

theorem in_hood : j ∈ hood i r ↔ Near r i j := by
  simp only [hood,Near,mem_image,mem_Icc,abs_le,eq_comm]

theorem hood_size (i : ZMod b) (r : ℕ) : (hood i r).card ≤ 2*r+1 := by
  apply card_image_le.trans
  rw [Int.card_Icc]
  omega

def Lipschitz (H : ZMod b → ℕ) : Prop := ∀ i, H i ≤ H (i+1)+1 ∧ H (i+1) ≤ H i+1

theorem Lipschitz.step {H : ZMod b → ℕ} (h : Lipschitz H) (e : Near 1 i j) :
    H i ≤ H j+1 := by
  rcases near_one e with rfl|rfl|rfl
  · omega
  · exact (h i).1
  · simpa using (h (i-1)).2

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

abbrev Node (b : ℕ) := ZMod b × ℕ
abbrev Field (b : ℕ) := Node b → Prop

def Climb (P : Field b) : ℕ → ZMod b → ℕ → Prop :=
  Nat.rec (motive := fun _ => ZMod b → ℕ → Prop)
    (fun _ l => l = 0) fun _ prev x l =>
      (∃ m, l = m+1 ∧ P (x,m) ∧ prev x m) ∨ prev (x+1) (l+1) ∨ prev (x-1) (l+1)

theorem climb_start (P : Field b) (i : ZMod b) (l : ℕ) : Climb P 0 i l ↔ l = 0 := Iff.rfl

theorem climb_step (P : Field b) (d : ℕ) (i : ZMod b) (l : ℕ) :
    Climb P (d+1) i l ↔ (∃ m, l = m+1 ∧ P (i,m) ∧ Climb P d i m) ∨
      Climb P d (i+1) (l+1) ∨ Climb P d (i-1) (l+1) := Iff.rfl

def Capped (P : Field b) (t : ℕ) : Prop := ∀ i l, P (i,l) → l < t

def level (P : Field b) (t : ℕ) (i : ZMod b) :=
  ((range (t+1)).filter (fun l => ∃ d, Climb P d i l)).sup id

variable {P : Field b} {l t d : ℕ}

theorem attained (P : Field b) (t : ℕ) (i : ZMod b) : ∃ d, Climb P d i (level P t i) := by
  let I := (range (t+1)).filter (fun l => ∃ d, Climb P d i l)
  have h : 0 ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega),0,rfl⟩
  obtain ⟨l,hl,he⟩ := exists_mem_eq_sup I ⟨0,h⟩ id
  change level P t i = l at he
  rw [he]
  exact (mem_filter.mp hl).2

theorem limited (h : Capped P t) (hd : Climb P d i l) : l ≤ t := by
  induction d generalizing i l with
  | zero => rw [climb_start] at hd; omega
  | succ d ih =>
    rw [climb_step] at hd
    rcases hd with ⟨m,rfl,hm,_⟩|hu|hu
    · exact h i m hm
    · exact le_trans (Nat.le_succ _) (ih hu)
    · exact le_trans (Nat.le_succ _) (ih hu)

theorem level_ge (h : Capped P t) (hd : Climb P d i l) : l ≤ level P t i :=
  le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (limited h hd)),d,hd⟩)

theorem clipped (h : Capped P t) (i : ZMod b) : level P t i ≤ t := by
  obtain ⟨_,he⟩ := attained P t i
  exact limited h he

theorem safe (h : Capped P t) (i : ZMod b) : ¬P (i,level P t i) := by
  intro he
  obtain ⟨d,hd⟩ := attained P t i
  have hx : Climb P (d+1) i (level P t i+1) := Or.inl ⟨_,rfl,he,hd⟩
  exact Nat.not_succ_le_self _ (level_ge h hx)

theorem ramp (h : Capped P t) : Lipschitz (level P t) := by
  intro x
  constructor
  · obtain ⟨d,hd⟩ := attained P t x
    cases hx : level P t x with
    | zero => omega
    | succ l =>
      rw [hx] at hd
      have hx' : Climb P (d+1) (x+1) l := Or.inr (Or.inr (by simpa using! hd))
      exact Nat.add_le_add_right (level_ge h hx') _
  · obtain ⟨d,hd⟩ := attained P t (x+1)
    cases hx : level P t (x+1) with
    | zero => omega
    | succ l =>
      rw [hx] at hd
      have hx' : Climb P (d+1) x l := Or.inr (Or.inl hd)
      exact Nat.add_le_add_right (level_ge h hx') _

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

def traces : ℕ → ZMod b → ℕ → Finset (Finset (Node b)) :=
  Nat.rec (motive := fun _ => ZMod b → ℕ → Finset (Finset (Node b)))
    (fun _ _ => {∅}) fun _ prev i l =>
      {∅} ∪ ((prev i (l-1)).image (insert (i,l-1)) ∪ (prev (i+1) (l+1) ∪ prev (i-1) (l+1)))

theorem traces_start (i : ZMod b) (l : ℕ) : traces 0 i l = {∅} := rfl

theorem traces_step (d : ℕ) (i : ZMod b) (l : ℕ) :
    traces (d+1) i l = {∅} ∪ ((traces d i (l-1)).image (insert (i,l-1)) ∪
      (traces d (i+1) (l+1) ∪ traces d (i-1) (l+1))) := rfl

theorem traces_size (d : ℕ) (i : ZMod b) (l : ℕ) : (traces d i l).card ≤ 4^d := by
  induction d generalizing i l with
  | zero => simp [traces_start]
  | succ d ih =>
    rw [traces_step,pow_succ]
    refine card_union_le _ _ |>.trans ((Nat.add_le_add le_rfl
      ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (ih _ _))
      ((card_union_le _ _).trans (Nat.add_le_add (ih _ _) (ih _ _)))))).trans ?_)
    rw [card_singleton]
    have : 0 < 4^d := by positivity
    omega

def Data (P : Field b) (d : ℕ) (i : ZMod b) (l : ℕ) (S : Finset (Node b)) :=
  d+l = 2*S.card ∧ l ≤ S.card ∧ ∀ x ∈ S, P x ∧
    (∃ m ≤ d, Climb P m x.1 (x.2+1)) ∧ Near (S.card-l) i x.1

def Short (P : Field b) (d : ℕ) (i : ZMod b) (l : ℕ) :=
  Climb P d i l ∧ ∀ m, Climb P m i l → d ≤ m

variable {P : Field b} {d l : ℕ} {S : Finset (Node b)}

theorem Data.lower (hs : Data P d j (l+1) S) (hn : Near 1 i j) :
    Data P (d+1) i l S := by
  obtain ⟨he,hl,h⟩ := hs
  refine ⟨by omega,by omega,?_⟩
  intro x hx
  obtain ⟨hp,⟨m,hm,hx'⟩,hr⟩ := h x hx
  exact ⟨hp,⟨m,by omega,hx'⟩,(hn.step hr).enlarge (by omega)⟩

theorem Data.raise (hs : Data P d i l S) (hm : Short P (d+1) i (l+1))
    (ha : P (i,l)) : Data P (d+1) i (l+1) (insert (i,l) S) := by
  obtain ⟨he,hl,h⟩ := hs
  have hs' : (i,l) ∉ S := by
    intro hx
    obtain ⟨m,hh,hc⟩ := (h _ hx).2.1
    have := hm.2 m hc
    omega
  simp only [Data,card_insert_of_notMem hs']
  refine ⟨by omega,by omega,?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨ha,⟨_,le_rfl,hm.1⟩,near_self _ _⟩
  obtain ⟨hp,⟨m,hh,hx'⟩,hr⟩ := h x hx
  exact ⟨hp,⟨m,by omega,hx'⟩,hr.enlarge (by omega)⟩

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {d l t : ℕ} {P : Field b}

theorem record (hm : Short P d i l) (r : ℕ) (hr : d ≤ r) :
    ∃ S ∈ traces r i l, Data P d i l S := by
  induction r generalizing i l d with
  | zero =>
    have hd : d = 0 := by omega
    subst d
    have h : l = 0 := hm.1
    exact ⟨∅,by simp [traces_start],by simp [Data,h]⟩
  | succ r ih =>
    cases d with
    | zero =>
      have h : l = 0 := hm.1
      exact ⟨∅,by simp [traces_step],by simp [Data,h]⟩
    | succ d =>
      have hd := hm.1
      rw [climb_step] at hd
      rw [traces_step]
      rcases hd with ⟨m,rfl,hp,hc⟩|hc|hc
      · have hm' : Short P d i m := ⟨hc,fun q hq => Nat.le_of_succ_le_succ
          (hm.2 (q+1) (Or.inl ⟨_,rfl,hp,hq⟩))⟩
        obtain ⟨S,hs,h⟩ := ih hm' (by omega)
        exact ⟨_,mem_union.mpr (Or.inr (mem_union.mpr (Or.inl
          (mem_image_of_mem _ hs)))),h.raise hm hp⟩
      · have hm' : Short P d (i+1) (l+1) := ⟨hc,fun q hq => Nat.le_of_succ_le_succ
          (hm.2 (q+1) (Or.inr (Or.inl hq)))⟩
        obtain ⟨S,hs,h⟩ := ih hm' (by omega)
        exact ⟨_,mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
          (mem_union.mpr (Or.inl hs))))),h.lower (next i)⟩
      · have hm' : Short P d (i-1) (l+1) := ⟨hc,fun q hq => Nat.le_of_succ_le_succ
          (hm.2 (q+1) (Or.inr (Or.inr hq)))⟩
        obtain ⟨S,hs,h⟩ := ih hm' (by omega)
        exact ⟨_,mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
          (mem_union.mpr (Or.inr hs))))),h.lower (prev i)⟩

def possibilities (i : ZMod b) (u : ℕ) : Finset (Finset (Node b)) :=
  ((range (u+1)).biUnion (traces (2*u) i)).filter
    (fun S => S.card = u ∧ ∀ x ∈ S, Near (u-1) i x.1)

theorem poss_size (i : ZMod b) (u : ℕ) : (possibilities i u).card ≤ 32^u := by
  apply (card_filter_le _ _).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := range (u+1)) fun l _ => traces_size (2*u) i l).trans
  rw [sum_const,card_range,smul_eq_mul,pow_mul,show 32=2*4^2 by decide,mul_pow]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self

theorem support (i : ZMod b) (t : ℕ) (P : Field b) (hp : 0 < level P t i) :
    ∃ u, level P t i ≤ u ∧ ∃ S ∈ possibilities i u, ∀ x ∈ S, P x := by
  let V := {d | Climb P d i (level P t i)}
  have h : V.Nonempty := attained P t i
  have hm : Short P (sInf V) i (level P t i) :=
    ⟨Nat.sInf_mem h,fun _ hh => Nat.sInf_le hh⟩
  obtain ⟨S,_,he,hl,hs⟩ := record hm _ le_rfl
  obtain ⟨T,ht,he',hl',ht'⟩ := record hm (2*S.card) (by omega)
  have heq : S.card = T.card := by omega
  refine ⟨S.card,hl,T,mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,mem_range.mpr
    (Nat.lt_succ_of_le hl),ht⟩,heq.symm,?_⟩,fun x hx => (ht' x hx).1⟩
  exact fun x hx => (ht' x hx).2.2.enlarge (by omega)

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

abbrev Point (b : ℕ) := Bool × Node b

def Apart (x y : Point b) := x.2.1 ≠ y.2.1 ∨ x.1 = y.1

def Spaced (x y : Node b) := ¬ Near (x.2+y.2-1) x.1 y.1

def Packed (U : Finset (Node b)) := (U : Set (Node b)).Pairwise Spaced

def weight (U : Finset (Node b)) := ∑ x ∈ U, x.2

def Selections (x : Node b) := (univ : Finset Bool) ×ˢ possibilities x.1 x.2

def sample (x : Bool × Finset (Node b)) : Finset (Point b) :=
  x.2.image (fun y => (x.1,y))

theorem sample_spec {x : Node b} {y : Bool × Finset (Node b)} (hy : y ∈ Selections x) :
    (sample y).card = x.2 ∧ ∀ p ∈ sample y, p.1 = y.1 ∧ Near (x.2-1) x.1 p.2.1 := by
  obtain ⟨he,hd⟩ := (mem_filter.mp (mem_product.mp hy).2).2
  refine ⟨(card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).trans he,?_⟩
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  exact ⟨rfl,hd a ha⟩

theorem sample_pair {x y : Node b} {p q : Point b} (hd : Spaced x y)
    (hx : 0 < x.2) (hy : 0 < y.2)
    (hp : Near (x.2-1) x.1 p.2.1) (hq : Near (y.2-1) y.1 q.2.1) :
    ¬Near 1 p.2.1 q.2.1 := by
  intro he
  exact hd (((hp.step he).step hq.rev).enlarge (by omega))

theorem sample_separated {U : Finset (Node b)} (h : Packed U) (hu : ∀ x ∈ U, 0 < x.2)
    {w : Node b → Bool × Finset (Node b)} (hw : ∀ x ∈ U, w x ∈ Selections x) :
    ((U.biUnion (sample ∘ w)) : Set (Point b)).Pairwise Apart ∧
      (U.biUnion (sample ∘ w)).card = weight U := by
  have hn {x y : Node b} (hx : x ∈ U) (hy : y ∈ U) (hd : x ≠ y)
      {p q : Point b} (hp : p ∈ sample (w x)) (hq : q ∈ sample (w y)) : p.2.1 ≠ q.2.1 :=
    fun he => sample_pair (h hx hy hd) (hu _ hx) (hu _ hy)
      ((sample_spec (hw _ hx)).2 _ hp).2 ((sample_spec (hw _ hy)).2 _ hq).2
      (by rw [he]; exact near_self _ _)
  constructor
  · intro p hp q hq _
    obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hp
    obtain ⟨y,hy,hq⟩ := mem_biUnion.mp hq
    by_cases he : x = y
    · subst y
      exact Or.inr (((sample_spec (hw _ hx)).2 _ hp).1.trans
        ((sample_spec (hw _ hx)).2 _ hq).1.symm)
    exact Or.inl (hn hx hy he hp hq)
  have hd : (U : Set (Node b)).PairwiseDisjoint (sample ∘ w) := by
    intro x hx y hy he
    exact disjoint_left.mpr fun _ hp hq => hn hx hy he hp hq rfl
  rw [card_biUnion hd,weight]
  exact sum_congr rfl fun x hx => (sample_spec (hw x hx)).1

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {U : Finset (Node b)}

theorem Spaced.rev {x y : Node b} (h : Spaced x y) : Spaced y x := by
  intro he
  rw [add_comm y.2] at he
  exact h he.rev

def halo (x : Node b) := hood x.1 (2*x.2)
def surround (U : Finset (Node b)) := U.biUnion halo

theorem surround_size (h : ∀ x ∈ U, 0 < x.2) :
    (surround U).card ≤ 5*weight U := by
  apply card_biUnion_le.trans
  rw [weight,mul_sum]
  apply sum_le_sum
  intro x hx
  exact (hood_size _ _).trans (by have := h x hx; omega)

theorem select (U : Finset (Node b)) :
    ∃ V ⊆ U, Packed V ∧ ∀ x ∈ U, ∃ y ∈ V, x.2 ≤ y.2 ∧ Near (2*y.2-1) y.1 x.1 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h|h
    · subst U;exact ⟨∅,Subset.rfl,by simp [Packed],by simp⟩
    obtain ⟨x,hx,hmax⟩ := exists_max_image U Prod.snd h
    let S := U.filter (Spaced x)
    have hs := filter_subset (Spaced x) U
    have hnx : x ∉ S := fun he => (mem_filter.mp he).2 (near_self _ _)
    have hl : S ⊂ U := ⟨hs,fun hu => hnx (hu hx)⟩
    obtain ⟨V,hv,hd,hw⟩ := ih S hl
    refine ⟨insert x V,insert_subset hx (hv.trans hs),?_,?_⟩
    · intro y hy z hz h'
      rcases mem_insert.mp hy with rfl|hy₀ <;> rcases mem_insert.mp hz with rfl|hz₀
      · exact False.elim (h' rfl)
      · exact (mem_filter.mp (hv hz₀)).2
      · exact ((mem_filter.mp (hv hy₀)).2).rev
      exact hd hy₀ hz₀ h'
    · intro y hy
      by_cases he : Spaced x y
      · obtain ⟨z,hz,h',hn⟩ := hw y (mem_filter.mpr ⟨hy,he⟩)
        exact ⟨z,mem_insert_of_mem hz,h',hn⟩
      have ht := hmax y hy
      exact ⟨x,mem_insert_self _ _,ht,(not_not.mp he).enlarge (by omega)⟩

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω : Type}

structure Pair (b : ℕ) (Ω : Type)  where

  t : ℕ
  alarm : Ω → Bool → Field b
  capped : ∀ a s, Capped (alarm a s) t

namespace Pair

variable (A : Pair b Ω)

def top (a : Ω) (s : Bool) (i : ZMod b) := level (A.alarm a s) A.t i

def high (a : Ω) (i : ZMod b) := max (A.top a false i) (A.top a true i)

theorem top_le (a : Ω) (s : Bool) (i : ZMod b) : A.top a s i ≤ A.high a i := by
  cases s
  · exact le_max_left _ _
  exact le_max_right _ _

theorem high_top (a : Ω) (i : ZMod b) : ∃ s, A.high a i = A.top a s i := by
  unfold high
  rcases le_total (A.top a false i) (A.top a true i) with h|h
  · exact ⟨true,max_eq_right h⟩
  exact ⟨false,max_eq_left h⟩

def traceAt (a : Ω) (x : Node b) :=
  A.high a x.1 ≤ x.2 ∧ ∃ y ∈ Selections x, ∀ p ∈ sample y, A.alarm a p.1 p.2

theorem bounded [NeZero b] (a : Ω) (x : Node b) (h : A.traceAt a x) :
    x.2 ≤ b*A.t := by
  obtain ⟨s,hs,hd⟩ := h.2
  have he := (mem_filter.mp (mem_product.mp hs).2).2.1
  have hu : s.2 ⊆ (univ : Finset (ZMod b)) ×ˢ range A.t := by
    intro p hp
    have hh := hd (s.1,p) (mem_image_of_mem _ hp)
    exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (A.capped _ _ _ _ hh)⟩
  simpa [he] using card_le_card hu

theorem where_high (a : Ω) (i : ZMod b) (h : 0 < A.high a i) :
    ∃ u, A.traceAt a (i,u) := by
  obtain ⟨s,hs⟩ := A.high_top a i
  rw [hs] at h
  obtain ⟨u,hu,S,hS,hp⟩ := support i A.t (A.alarm a s) h
  refine ⟨u,hs.le.trans hu,(s,S),mem_product.mpr ⟨mem_univ _,hS⟩,?_⟩
  intro p hh
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
  exact hp _ hx

end Pair

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω : Type}

namespace Pair

variable (A : Pair b Ω)

theorem choice_weight {U : Finset (Node b)} (hu : ∀ x ∈ U, 0 < x.2) :
    (∏ x ∈ U, ((Selections x).card:ℝ)) ≤ Real.exp (5*weight U) := by
  have he : (64:ℝ) ≤ Real.exp 5 := by
    have hn := pow_le_pow_left₀ (show (0:ℝ) ≤ 27/10 by norm_num)
      (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 5
    rw [← Real.exp_nat_mul] at hn
    norm_num at hn
    linarith only [hn]
  rw [weight,Nat.cast_sum,mul_sum,Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro x hx
  have hc : (Selections x).card ≤ 64^x.2 := by
    rw [Selections,card_product,card_univ,Fintype.card_bool,show 64=2*32 by decide,mul_pow]
    exact Nat.mul_le_mul (by have := hu x hx; have := Nat.lt_two_pow_self (n := x.2);omega)
      (poss_size _ _)
  rw [mul_comm,Real.exp_nat_mul]
  exact (show ((Selections x).card:ℝ) ≤ 64^x.2 by exact_mod_cast hc).trans
    (pow_le_pow_left₀ (by norm_num) he _)

end Pair

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

def digit (H : ZMod b → ℕ) (i : ZMod b) := H (i+1)+1-H i

theorem digit_lt {H : ZMod b → ℕ} (hh : Lipschitz H) (i : ZMod b) :
    digit H i < 3 := by
  have := hh i
  unfold digit
  omega

theorem recover {H K : ZMod b → ℕ} (hh : Lipschitz H) (hk : Lipschitz K)
    {r : ℕ} (he : H i = K i) (hd : ∀ j, Near r i j → digit H j = digit K j)
    (hn : Near r i j) : H j = K j := by
  have hx (x : ZMod b) (h : Near r i x) : H x = K x ↔ H (x+1) = K (x+1) := by
    have := hd x h
    have h₁ := hh x
    have h₂ := hk x
    unfold digit at this
    omega
  obtain ⟨a,ha,rfl⟩ := hn
  have hm : a.natAbs ≤ r := by exact_mod_cast (Int.natCast_natAbs a).le.trans ha
  have hp (n : ℕ) (hr : n ≤ r) :
      H (i+n) = K (i+n) ∧ H (i-(n:ZMod b)) = K (i-n) := by
    induction n with
    | zero => simp [he]
    | succ n ih =>
      have hs := ih (by omega)
      constructor
      · rw [Nat.cast_succ,← add_assoc]
        refine (hx _ ⟨n,?_,?_⟩).mp hs.1
        · rw [abs_of_nonneg (by positivity)]; omega
        simp
      rw [Nat.cast_succ]
      refine (hx _ ⟨-((n:ℤ)+1),?_,?_⟩).mpr ?_
      · rw [abs_le];omega
      · simp [sub_eq_add_neg]
      rw [← sub_sub,sub_add_cancel]
      exact hs.2
  rcases Int.natAbs_eq a with h|h
  · rw [h,Int.cast_natCast]
    exact (hp _ hm).1
  · conv_lhs => rw [h,Int.cast_neg,Int.cast_natCast,← sub_eq_add_neg]
    conv_rhs => rw [h,Int.cast_neg,Int.cast_natCast,← sub_eq_add_neg]
    exact (hp _ hm).2

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω : Type}

namespace Pair

variable (A : Pair b Ω)

abbrev Code (U : Finset (Node b)) := (∀ x, x ∈ U → Bool → ℕ) ×
  (∀ j, j ∈ surround U → Bool → ℕ)

def marks (U : Finset (Node b)) : Finset (Code U) :=
  U.pi (fun x => Fintype.piFinset fun _ : Bool => range (x.2+1)) ×ˢ
    (surround U).pi (fun _ => Fintype.piFinset fun _ : Bool => range 3)

def sign (U : Finset (Node b)) (a : Ω) : Code U :=
  (fun x _ s => A.top a s x.1, fun j _ s => digit (A.top a s) j)

variable {U : Finset (Node b)}

theorem sign_mem {a : Ω} (h : ∀ x ∈ U, A.traceAt a x) : A.sign U a ∈ marks U := by
  apply mem_product.mpr
  constructor <;> refine mem_pi.mpr fun x hx => Fintype.mem_piFinset.mpr fun s => mem_range.mpr ?_
  · exact Nat.lt_succ_of_le ((A.top_le a s x.1).trans (h x hx).1)
  exact digit_lt (ramp (A.capped a s)) x

theorem sign_eq {a a' : Ω} (h : A.sign U a = A.sign U a') (hj : j ∈ surround U) (s : Bool) :
    A.top a s j = A.top a' s j := by
  obtain ⟨x,hx,hj⟩ := mem_biUnion.mp hj
  refine recover (ramp (A.capped a s)) (ramp (A.capped a' s))
    (congrArg (fun c : Code U => c.1 x hx s) h) ?_ (in_hood.mp hj)
  intro i hi
  have hm : i ∈ surround U := mem_biUnion.mpr ⟨x,hx,in_hood.mpr hi⟩
  exact congrArg (fun c : Code U => c.2 i hm s) h

theorem marks_size (hu : ∀ x ∈ U, 0 < x.2) :
    ((marks U).card:ℝ) ≤ Real.exp (14*weight U) := by
  have h : (marks U).card ≤ (4*9^5)^weight U := by
    simp only [marks,card_product,card_pi,Fintype.card_piFinset,card_range,prod_const,
      card_univ,Fintype.card_bool]
    rw [mul_pow,← pow_mul (9:ℕ)]
    apply Nat.mul_le_mul
    · rw [weight,← prod_pow_eq_pow_sum]
      apply Finset.prod_le_prod
      intro x _
      rw [show 4 = 2^2 by decide,← pow_mul,mul_comm 2,pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := x.2)) _
    exact Nat.pow_le_pow_right (by decide) (surround_size hu)
  have hn := pow_le_pow_left₀ (show (0:ℝ) ≤ 27/10 by norm_num)
    (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 14
  rw [← Real.exp_nat_mul] at hn
  norm_num at hn
  rw [mul_comm,Real.exp_nat_mul]
  exact (show ((marks U).card:ℝ) ≤ (4*9^5)^weight U by exact_mod_cast h).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith only [hn]) _)

end Pair

end Roof

end

section

namespace Roof

variable {b : ℕ} {i j k : ZMod b}

variable {Ω : Type}

namespace Pair

variable (A : Pair b Ω)

def noted (U : Finset (Node b)) (a : Ω) := ∀ x ∈ U, A.traceAt a x

def Covers (a : Ω) (W : ZMod b → Prop) (U : Finset (Node b)) :=
  ∀ i, W i → ∃ x ∈ U, A.high a i ≤ x.2 ∧ Near (2*x.2-1) x.1 i

theorem covers_halo {a : Ω} {W : ZMod b → Prop} {U : Finset (Node b)}
    (hc : A.Covers a W U) (hw : W i) (hp : 0 < A.high a i)
    (hn : Near 1 i j) : j ∈ surround U := by
  obtain ⟨x,hx,he,ht⟩ := hc i hw
  exact mem_biUnion.mpr ⟨x,hx,in_hood.mpr ((ht.step hn).enlarge (by omega))⟩

theorem covering [NeZero b] {V : Finset (Node b)} (a : Ω) (W : ZMod b → Prop)
    (hw : ∀ i, W i → 0 < A.high a i ∧
      ∀ u, A.high a i ≤ u → u ≤ b*A.t → (i,u) ∈ V) :
    ∃ U ⊆ V, Packed U ∧ A.noted U a ∧ A.Covers a W U := by
  let S := V.filter (fun x => W x.1 ∧ A.traceAt a x)
  obtain ⟨U,hu,hp,hc⟩ := select S
  refine ⟨U,hu.trans (filter_subset _ _),hp,fun x hx => (mem_filter.mp (hu hx)).2.2,?_⟩
  intro i hi
  obtain ⟨u,h⟩ := A.where_high a i (hw i hi).1
  have hs := (hw i hi).2 u h.1 (A.bounded _ _ h)
  obtain ⟨x,hx,h',hn⟩ := hc (i,u) (mem_filter.mpr ⟨hs,hi,h⟩)
  exact ⟨x,hx,h.1.trans h',hn⟩

end Pair
end Roof
end

end CoulombBEC
