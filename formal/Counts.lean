import Savings
/- The private-face count pays for all artificial edges. -/
set_option autoImplicit false
open Finset
namespace Sauer
variable {α : Type*} [DecidableEq α] {F M : Family α} {U T : Finset α}
    {k : ℕ} {W : Finset α → Finset α} {f : Finset α → α → α}

abbrev Ticket (α : Type*) := Finset α × α

def bundle (M : Family α) (W : Finset α → Finset α) : Finset (Ticket α) :=
  M.biUnion fun U => (W U).image (Prod.mk U)

theorem mem_bundle {x : α} : (U,x) ∈ bundle M W ↔ U ∈ M ∧ x ∈ W U := by
  constructor
  · intro h
    obtain ⟨V,hv,h'⟩ := mem_biUnion.mp h
    obtain ⟨y,hy,e⟩ := mem_image.mp h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨hv,hy⟩
  · exact fun h => mem_biUnion.mpr ⟨U,h.1,mem_image.mpr ⟨x,h.2,rfl⟩⟩

theorem size_bundle (M : Family α) (W : Finset α → Finset α) :
    (bundle M W).card = ∑ U ∈ M, (W U).card := by
  unfold bundle
  rw [card_biUnion]
  · exact sum_congr rfl fun U _ => card_image_of_injective _
      (fun x y h => (Prod.mk.inj h).2)
  · intro U _ V _ hne
    refine disjoint_left.mpr ?_
    intro z h1 h2
    obtain ⟨x,_,rfl⟩ := mem_image.mp h1
    obtain ⟨y,_,he⟩ := mem_image.mp h2
    exact hne (Prod.mk.inj he).1.symm

noncomputable def evenSites (F M : Family α) : Family α :=
  M.filter (fun U => (marks M F U).card % 2 = 0)

noncomputable def total (F M : Family α) : ℕ := ∑ U ∈ M, fee (marks M F U)

theorem room (hm : MaximalSize F M) :
    (overlap F M).card + (evenSites F M).card + 2*total F M ≤ F.card := by
  classical
  let L := bundle M (marks M F)
  have pick : ∀ t ∈ L, ∃ P, Private M F t.1 P ∧ t.2 ∈ t.1 ∧ t.2 ∉ P := by
    rintro ⟨U,x⟩ h
    obtain ⟨hx,P,hp,hxP⟩ := marked.mp (mem_bundle.mp h).2
    exact ⟨P,hp,hx,hxP⟩
  choose! g pg lg eg using pick
  have inj : Set.InjOn g ↑L := by
    rintro ⟨U,x⟩ hx ⟨V,y⟩ hy e
    have hu := (mem_bundle.mp hx).1
    have a := pg _ hx
    have b := pg _ hy
    change Private M F U (g (U,x)) at a
    change Private M F V (g (V,y)) at b
    change g (U,x) = g (V,y) at e
    rw [← e] at b
    have eq := a.eq hu b
    subst V
    have hn : y ∉ g (U,x) := by rw [e]; exact eg _ hy
    exact Prod.ext rfl (a.hit.unique (lg _ hx) (eg _ hx) (lg _ hy) hn)
  have sub : M ∪ L.image g ⊆ F \ overlap F M := by
    intro P hp
    rcases mem_union.mp hp with hi|hi
    · exact mem_sdiff.mpr ⟨hm.1 hi,fun h => (mem_overlap.mp h).2.1 hi⟩
    obtain ⟨⟨U,x⟩,hx,rfl⟩ := mem_image.mp hi
    have z := pg _ hx
    exact mem_sdiff.mpr ⟨z.mem,fun h => (mem_overlap.mp h).2.2 _ (mem_bundle.mp hx).1 z⟩
  have dis : Disjoint M (L.image g) := by
    refine disjoint_left.mpr ?_
    intro P hp hh
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hh
    exact (pg _ ht).out hp
  have hcnt := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injOn inj] at hcnt
  have hF := card_sdiff_add_card_eq_card
    (show overlap F M ⊆ F from fun _ h => (mem_overlap.mp h).1)
  have balance : (evenSites F M).card + 2 * total F M = M.card + L.card := by
    unfold evenSites total L
    rw [size_bundle,two_mul,← sum_add_distrib]
    have ei : (M.filter (fun U => (marks M F U).card % 2 = 0)).card =
        ∑ U ∈ M, if (marks M F U).card % 2 = 0 then 1 else 0 := by
      rw [← sum_filter]; simp
    rw [ei,← sum_add_distrib]
    conv_rhs =>
      arg 1
      rw [show M.card = ∑ _ ∈ M, (1:ℕ) by simp]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro U _
    unfold fee
    split <;> omega
  omega

end Sauer
