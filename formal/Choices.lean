import Base

/- An independent transversal when each option excludes at most one
   option at another site. Only the finite sets of available options enter. -/
set_option autoImplicit false
open Finset
namespace Sauer
variable {ι β : Type*}

private lemma hasOther {s : Finset β} (hs : 2 ≤ s.card) (P : β → Prop)
    (hu : ∀ a ∈ s, ∀ b ∈ s, P a → P b → a = b) : ∃ a ∈ s, ¬ P a := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hs
  by_contra! h
  exact hab (hu _ ha _ hb (h a ha) (h b hb))

private lemma distinct_of_both {s t : Finset β} (hs : 2 ≤ s.card) (ht : t.card < 2)
    : ∃ a ∈ s, a ∉ t := by
  by_contra! hn
  have he : s ⊆ t := hn
  exact Nat.not_le.mpr ht (hs.trans (card_le_card he))

theorem choices [DecidableEq ι] [Nonempty β] (R : ι → β → ι → β → Prop)
    (sym : ∀ i x j y, R i x j y → R j y i x)
    (s : Finset ι) (O : ι → Finset β)
    (non : ∀ i ∈ s, (O i).Nonempty)
    (single : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 ≤ (O i).card ∨ 2 ≤ (O j).card)
    (unique : ∀ i ∈ s, ∀ x ∈ O i, ∀ j ∈ s, ∀ y ∈ O j, ∀ l ∈ s, ∀ z ∈ O l,
       i ≠ j → i ≠ l → R i x j y → R i x l z → j = l ∧ y = z) :
    ∃ f : ι → β, (∀ i ∈ s, f i ∈ O i) ∧
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ R i (f i) j (f j) := by
  classical
  induction s using Finset.strongInductionOn generalizing O with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s; exact ⟨fun _ => Classical.arbitrary _, by simp⟩
    obtain ⟨i, hi, small⟩ := exists_min_image s (fun i => (O i).card) h
    obtain ⟨x, hx⟩ := non i hi
    let T := s.erase i
    have mem : ∀ {j}, j ∈ T → j ∈ s := fun {_} h => (mem_erase.mp h).2
    have neq : ∀ {j}, j ∈ T → i ≠ j := fun {_} h => (mem_erase.mp h).1.symm
    have large : ∀ j ∈ T, 2 ≤ (O j).card := by
      intro j hj
      exact (single _ hi _ (mem hj) (neq hj)).elim (fun hl => hl.trans (small _ (mem hj))) id
    let O' := fun j => (O j).filter (fun y => ¬ R i x j y)
    have sub : ∀ j, O' j ⊆ O j := fun _ => filter_subset _ _
    have non' : ∀ j ∈ T, (O' j).Nonempty := by
      intro j hj
      have hh := unique i hi x hx j (mem hj)
      obtain ⟨y, hy, hv⟩ := hasOther (large _ hj) (R i x j) (fun u hu v hv h1 h2 =>
        (hh u hu j (mem hj) v hv (neq hj) (neq hj) h1 h2).2)
      exact ⟨y,mem_filter.mpr ⟨hy,hv⟩⟩
    have hit : ∀ j ∈ T, (O' j).card < 2 → ∃ y ∈ O j, R i x j y := by
      intro j hj hc
      obtain ⟨y, hy, hn⟩ := distinct_of_both (large _ hj) hc
      exact ⟨y, hy, by_contradiction (fun h => hn (mem_filter.mpr ⟨hy,h⟩))⟩
    have single' : ∀ j ∈ T, ∀ l ∈ T, j ≠ l → 2 ≤ (O' j).card ∨ 2 ≤ (O' l).card := by
      intro j hj l hl hjl
      by_contra! h'
      obtain ⟨y,hy,h1⟩ := hit j hj h'.1
      obtain ⟨z,hz,h2⟩ := hit l hl h'.2
      exact hjl (unique _ hi _ hx _ (mem hj) _ hy _ (mem hl) _ hz (neq hj) (neq hl) h1 h2).1
    obtain ⟨f, hf, safe⟩ := ih T (erase_ssubset hi) O' non' single'
      (fun j hj y hy l hl z hz k hk w hw => unique _ (mem hj) _ (sub _ hy)
         _ (mem hl) _ (sub _ hz) _ (mem hk) _ (sub _ hw))
    let g : ι → β := fun j => if j = i then x else f j
    have gi : g i = x := if_pos rfl
    have rest : ∀ j ∈ T, g j = f j := fun _ hj => if_neg (neq hj).symm
    have clean : ∀ j ∈ T, ¬ R i (g i) j (g j) := by
      intro j hj
      rw [gi,rest _ hj]
      exact (mem_filter.mp (hf _ hj)).2
    refine ⟨g, ?_, ?_⟩
    · intro j hj
      by_cases ji : j = i
      · rw [ji,gi]; exact hx
      have ht : j ∈ T := mem_erase.mpr ⟨ji,hj⟩
      rw [rest _ ht]; exact sub j (hf _ ht)
    · intro j hj l hl jl
      by_cases hji : j = i
      · subst j; exact clean _ (mem_erase.mpr ⟨jl.symm,hl⟩)
      have jt : j ∈ T := mem_erase.mpr ⟨hji,hj⟩
      by_cases hli : l = i
      · subst l; exact fun h => clean _ jt (sym _ _ _ _ h)
      have lt : l ∈ T := mem_erase.mpr ⟨hli,hl⟩
      rw [rest _ jt,rest _ lt]
      exact safe _ jt _ lt jl
end Sauer
