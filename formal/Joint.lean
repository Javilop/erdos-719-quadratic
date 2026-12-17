import Base
import Mathlib.Algebra.BigOperators.Ring.Finset
/- A single independent set controls both ways of spending the marks.
The marginal cost of a mixed incidence is charged at rate one third. -/
set_option autoImplicit false
open Finset
namespace Sauer.Joint
variable {α : Type*} [DecidableEq α]

def weight (r b : ℕ) := (r-3)*(r-3) + (2*r-3)*(3-b)

private lemma square (a b : ℕ) : 2*a*b ≤ a*a+b*b := by
  rcases le_total a b with h|h
  · have h' := Nat.sub_add_cancel h
    generalize b-a = c at h'
    rw [← h']
    nlinarith
  · have h' := Nat.sub_add_cancel h
    generalize a-b = c at h'
    rw [← h']
    nlinarith

private lemma price (r x b : ℕ) (hr : 3 ≤ r) :
    (2*r-1)*(x+1) ≤ (x+1)*(x+2*b)+weight r b := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr
  have ha : 2*(3+a)-1 = 5+2*a := by omega
  have hb : 2*(3+a)-3 = 3+2*a := by omega
  unfold weight
  rw [ha,hb,show 3+a-3=a by omega]
  by_cases h : b < 3
  · have u : b=0 ∨ b=1 ∨ b=2 := by omega
    rcases u with rfl|rfl|rfl
    · norm_num1; nlinarith [square (a+3) (x+1)]
    · norm_num1; nlinarith [square (a+2) (x+1)]
    · norm_num1; nlinarith [square (a+1) (x+1)]
  · rw [show 3-b=0 by omega]
    nlinarith [square a (x+1),Nat.mul_le_mul_left (x+1) (show 3 ≤ b by omega)]

private def row (D : Finset (α × α)) (s : Finset α) (x : α) : Finset α :=
  s.filter (fun y => (x,y) ∈ D)

private lemma sumrows (D : Finset (α × α)) (s : Finset α) :
    ∑ x ∈ s, (row D s x).card ≤ D.card := by
  let C := fun x => (row D s x).image (Prod.mk x)
  have hc : ∀ x, (C x).card = (row D s x).card := by
    intro x
    exact card_image_of_injective _ (fun y z h => (Prod.mk.inj h).2)
  have hd : (s : Set α).PairwiseDisjoint C := by
    intro x _ y _ hne
    refine disjoint_left.mpr ?_
    intro z h1 h2
    obtain ⟨u,_,rfl⟩ := mem_image.mp h1
    obtain ⟨v,_,h⟩ := mem_image.mp h2
    exact hne (Prod.mk.inj h).1.symm
  have he : s.biUnion C ⊆ D := by
    intro z hz
    obtain ⟨x, _, h1⟩ := mem_biUnion.mp hz
    obtain ⟨v, h2, rfl⟩ := mem_image.mp h1
    exact (mem_filter.mp h2).2
  have h := card_le_card he
  rw [card_biUnion hd] at h
  simpa only [hc] using h

private theorem weightSym (r : ℕ) (hr : 3 ≤ r) (b : α → ℕ) (D : Finset (α × α))
    (loop : ∀ x, (x,x) ∉ D) (sym : ∀ x y, (x,y) ∈ D → (y,x) ∈ D)
    (s : Finset α) :
    ∃ P ⊆ s, (∀ x ∈ P, ∀ y ∈ P, (x,y) ∉ D) ∧
        (2*r-1)*s.card ≤ (∑ x ∈ s, ((row D s x).card + 2*b x)) +
          ∑ x ∈ P, weight r (b x) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s; exact ⟨∅, Subset.rfl, by simp⟩
    obtain ⟨v, hv, hl⟩ := exists_min_image s (fun x => (row D s x).card + 2*b x) h
    let d := (row D s v).card
    let N := insert v (row D s v)
    let T := s \ N
    have hvs : v ∈ N := mem_insert_self _ _
    have hvT : v ∉ T := fun h' => (mem_sdiff.mp h').2 hvs
    have hT : T ⊂ s := ⟨sdiff_subset, fun h' => hvT (h' hv)⟩
    have hN : N ⊆ s := insert_subset hv (filter_subset _ _)
    have nc : N.card = d+1 := card_insert_of_notMem
      (fun h' => loop v (mem_filter.mp h').2)
    obtain ⟨P, hp, hi, bound⟩ := ih T hT
    have hvP : v ∉ P := fun h' => hvT (hp h')
    refine ⟨insert v P, insert_subset hv (hp.trans hT.1), ?_, ?_⟩
    · have haux : ∀ x ∈ P, (v,x) ∉ D := by
        intro x hx h'
        exact (mem_sdiff.mp (hp hx)).2 (mem_insert_of_mem
          (mem_filter.mpr ⟨hT.1 (hp hx), h'⟩))
      intro x hx y hy
      rcases mem_insert.mp hx with rfl|hxx <;> rcases mem_insert.mp hy with rfl|hyy
      · exact loop _
      · exact haux _ hyy
      · exact fun h' => haux _ hxx (sym _ _ h')
      · exact hi _ hxx _ hyy
    · have nt : T.card + N.card = s.card := card_sdiff_add_card_eq_card hN
      have hsum : ∑ x ∈ T, ((row D T x).card+2*b x) ≤ ∑ x ∈ T, ((row D s x).card+2*b x) := by
        exact sum_le_sum (fun x _ => Nat.add_le_add_right
            (card_le_card (filter_subset_filter _ hT.1)) _)
      have hs : (d+1)*(d+2*b v) ≤ ∑ x ∈ N, ((row D s x).card + 2*b x) := by
        have h' := sum_le_sum (s := N) (f := fun _ => d+2*b v)
          (g := fun x => (row D s x).card + 2*b x) (fun x hx => hl x (hN hx))
        simpa only [sum_const, smul_eq_mul, nc] using h'
      have split : (∑ x ∈ T, ((row D s x).card+2*b x)) +
          ∑ x ∈ N, ((row D s x).card+2*b x) =
            ∑ x ∈ s, ((row D s x).card+2*b x) := sum_sdiff hN
      rw [sum_insert hvP, ← nt, nc,mul_add]
      have h := price r d (b v) hr
      omega

theorem weighted (r : ℕ) (hr : 3 ≤ r) (b : α → ℕ)
    (E : Finset (α × α)) (loop : ∀ x, (x,x) ∉ E) (s : Finset α) :
    ∃ P ⊆ s, (∀ x ∈ P, ∀ y ∈ P, (x,y) ∉ E) ∧
          (2*r-1)*s.card ≤ 2*E.card + 2*(∑ x ∈ s, b x) +
              (r-3)*(r-3)*P.card + (2*r-3)*∑ x ∈ P, (3-b x) := by
  let D := E ∪ E.image Prod.swap
  have aux : ∀ x y, (x,y) ∈ D ↔ (x,y) ∈ E ∨ (y,x) ∈ E := by
    intro x y
    rw [show D = E ∪ E.image Prod.swap from rfl, mem_union]
    apply or_congr_right
    constructor
    · intro h
      obtain ⟨⟨u,v⟩, hz, eq⟩ := mem_image.mp h
      have he : (v,u) = (x,y) := eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hz
    · intro h
      exact mem_image.mpr ⟨(y,x), h, rfl⟩
  have hd : ∀ x, (x,x) ∉ D := by simp [aux, loop]
  have hs : ∀ x y, (x,y) ∈ D → (y,x) ∈ D := by
    intro x y h
    exact (aux y x).mpr ((aux x y).mp h).symm
  obtain ⟨P,hP,hI,hc⟩ := weightSym r hr b D hd hs s
  refine ⟨P,hP,fun x hx y hy h => hI x hx y hy ((aux x y).mpr (.inl h)),?_⟩
  have h1 : D.card ≤ E.card + (E.image Prod.swap).card := card_union_le _ _
  have h2 := card_image_le (s := E) (f := Prod.swap)
  have h3 := sumrows D s
  simp only [weight,sum_add_distrib,← Finset.mul_sum,sum_const,smul_eq_mul] at hc
  rw [Nat.mul_comm P.card] at hc
  nlinarith only [hc,h1,h2,h3]
end Sauer.Joint
