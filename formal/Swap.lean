import Exchange
set_option autoImplicit false
open Finset
namespace Sauer
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P : Finset α}

noncomputable def contacts (M : Family α) (T : Finset α) := by
  classical
  exact M.filter fun U => Touch U T

theorem in_contact : U ∈ contacts M T ↔ U ∈ M ∧ Touch U T := by
  classical
  exact mem_filter

theorem long_contact (hm : MaximalSize F M) (ht : T ∈ F) (hn : T ∉ M)
    (npr : ∀ U ∈ M, ¬ Private M F U T) :
    2 ≤ (contacts M T).card := by
  by_contra! h
  obtain ⟨U,hu,hut⟩ := hm.hit ht
  exact npr _ hu ⟨ht,hn,hut,fun V hv hvt =>
    card_le_one.mp (show (contacts M T).card ≤ 1 by omega)
      _ (in_contact.mpr ⟨hv,hvt⟩) _ (in_contact.mpr ⟨hu,hut⟩)⟩

private theorem larger (hm : MaximalSize F M) (ht : T ∈ F)
    (f : Finset α → Finset α)
    (hf : ∀ U ∈ contacts M T, Private M F U (f U))
    (safe : ∀ U ∈ contacts M T, ¬Touch (f U) T)
    (sep : ∀ U ∈ contacts M T, ∀ V ∈ contacts M T, U ≠ V → ¬ Touch (f U) (f V)) :
    False := by
  classical
  let Z := contacts M T
  let g := fun U => if U ∈ Z then f U else U
  have g1 : ∀ U ∈ Z, g U = f U := fun _ h => if_pos h
  have g2 : ∀ U ∉ Z, g U = U := fun _ h => if_neg h
  have noth : ∀ U ∈ M, U ∉ Z → ¬Touch U T :=
    fun _ hu ho hh => ho (in_contact.mpr ⟨hu,hh⟩)
  have no : ∀ U ∈ M, ¬Touch (g U) T := by
    intro U hu
    by_cases hz : U ∈ Z
    · rw [g1 _ hz]; exact safe _ hz
    · rw [g2 _ hz]; exact noth _ hu hz
  have ok : ∀ U ∈ M, ∀ V ∈ M, Touch (g U) (g V) → U = V := by
    intro U hu V hv h
    by_cases h1 : U ∈ Z
    · rw [g1 _ h1] at h
      by_cases h2 : V ∈ Z
      · rw [g1 _ h2] at h
        exact by_contradiction fun e => sep _ h1 _ h2 e h
      · rw [g2 _ h2] at h
        exact ((hf _ h1).only _ hv h.symm).symm
    · rw [g2 _ h1] at h
      by_cases h2 : V ∈ Z
      · rw [g1 _ h2] at h
        exact (hf _ h2).only _ hu h
      · rw [g2 _ h2] at h
        exact hm.2.1 _ hu _ hv h
  have inj : Set.InjOn g ↑M := by
    intro U hu V hv he
    exact ok _ hu _ hv (by rw [he]; exact self_touch _)
  have sub : M.image g ⊆ F := by
    intro A ha
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    by_cases hz : X ∈ Z
    · rw [g1 _ hz]; exact (hf _ hz).mem
    · rw [g2 _ hz]; exact hm.1 hx
  have packed : Packed (M.image g) := by
    intro U hu V hv h
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hv
    exact congrArg g (ok _ hx _ hy h)
  have outside : ∀ A ∈ M.image g, ¬Touch A T := by
    intro A ha
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    exact no _ hx
  have h := hm.2.2 _ (insert_subset ht sub) (packed.add outside)
  rw [card_insert_of_notMem (fun t => outside _ t (self_touch _)), card_image_of_injOn inj] at h
  omega

private theorem many (h : Heavy M F T U) :
    ∃ B C, B ≠ C ∧ Alternative M F T U B ∧ Alternative M F T U C := by
  obtain ⟨y,hy,hyT⟩ := h.mark
  have card : 1 < ((marks M F U).erase y).card := by
    rw [card_erase_of_mem hy]; have := h.count; omega
  obtain ⟨x,hx,z,hz,hne⟩ := one_lt_card.mp card
  obtain ⟨hx',hxM⟩ := mem_erase.mp hx
  obtain ⟨hz',hzM⟩ := mem_erase.mp hz
  obtain ⟨hxU,B,hb,hxB⟩ := marked.mp hxM
  obtain ⟨hzU,C,hc,hzC⟩ := marked.mp hzM
  refine ⟨B,C,?_,⟨hb,x,hxU,h.hit.keep (mark_sub hy) hyT hxU hx',hxB⟩,
    ⟨hc,z,hzU,h.hit.keep (mark_sub hy) hyT hzU hz',hzC⟩⟩
  intro e; subst C
  exact hne (hb.hit.unique hxU hxB hzU hzC)

theorem no_heavy (hm : MaximalSize F M) (hf : Uniform k F)
    (ht : T ∈ F) (hc : 2 ≤ (contacts M T).card)
    (hh : ∀ U ∈ contacts M T, Heavy M F T U) : False := by
  classical
  let Z := contacts M T
  let O := fun U => F.filter (Alternative M F T U)
  have om : ∀ U P, P ∈ O U ↔ Alternative M F T U P := by
    intro U P
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.priv.mem,h⟩⟩
  have big : ∀ U ∈ Z, 2 ≤ (O U).card := by
    intro U hu
    obtain ⟨B,C,hbc,hb,hc'⟩ := many (hh U hu)
    exact one_lt_card.mpr ⟨B,(om _ _).mpr hb,C,(om _ _).mpr hc',hbc⟩
  obtain ⟨f,mem,sep⟩ := choices (fun _ x _ y => Touch x y)
      (fun _ _ _ _ h => h.symm) Z O
      (fun U hu => card_pos.mp (by have := big U hu; omega))
      (fun U hu _ _ _ => Or.inl (big U hu))
      (fun U hu A ha V hv B hb W hw C hc' e e' x y =>
        ((om U A).mp ha).exclusive ((om V B).mp hb) ((om W C).mp hc')
          hm hf (hh _ hu) (hh _ hv) (hh _ hw) e e' x y ht)
  have good : ∀ U ∈ Z, Alternative M F T U (f U) := fun U hu => (om _ _).mp (mem U hu)
  apply larger hm ht f (fun U hu => (good U hu).priv) _ sep
  intro U hu
  obtain ⟨V,hv⟩ := card_pos.mp (show 0 < (Z.erase U).card by
    rw [card_erase_of_mem (show U ∈ Z from hu)]; change 2 ≤ Z.card at hc; omega)
  obtain ⟨hne,hvZ⟩ := mem_erase.mp hv
  exact (good U hu).safe hm hf (hh _ hu) (hh _ hvZ) hne.symm
end Sauer
