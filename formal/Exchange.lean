import Packing
import Choices

/- A simultaneous exchange at a member all of whose packing contacts
   are marked and have at least three marks. -/
set_option autoImplicit false
open Finset
namespace Sauer
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V W T P Q R : Finset α} {x y z : α}

theorem close_of_size (h : U.card = V.card)
    (huv : ∀ a ∈ U, a ∉ V → ∀ b ∈ U, b ∉ V → a = b) : Touch U V := by
  have ht : (U \ V).card ≤ 1 := card_le_one.mpr (by
    intro a ha b hb
    exact huv _ (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2 _ (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2)
  exact ⟨ht,by rwa [← card_sdiff_comm h]⟩

theorem same_outside (ht : Touch U T) (hv : Touch V T)
    (hc : U.card = V.card) (hu : x ∈ U) (hn : x ∉ T) (hx : x ∈ V) :
    Touch U V := by
  apply close_of_size hc
  intro a ha h1 b hb h2
  exact hv.symm.unique (ht.keep hu hn ha (fun e => h1 (e.symm ▸ hx))) h1
    (ht.keep hu hn hb (fun e => h2 (e.symm ▸ hx))) h2

structure Heavy (M F : Family α) (T U : Finset α) : Prop where
  mem : U ∈ M
  hit : Touch U T
  mark : ∃ y ∈ marks M F U, y ∉ T
  count : 3 ≤ (marks M F U).card

structure Alternative (M F : Family α) (T U P : Finset α) : Prop where
  priv : Private M F U P
  miss : ∃ c ∈ U, c ∈ T ∧ c ∉ P

theorem Alternative.separate (a : Alternative M F T U P)
    (hm : MaximalSize F M) (hu : Heavy M F T U)
    (hz : z ∈ P) (ho : z ∉ U) :
    ∃ B, Private M F U B ∧ T ∩ U ⊆ B ∧ z ∈ B := by
  obtain ⟨y,hy,hy'⟩ := hu.mark
  obtain ⟨hyU,B,hB,hb⟩ := marked.mp hy
  obtain ⟨c,hc,hct,hcp⟩ := a.miss
  have hyp := a.priv.hit.keep hc hcp hyU (fun e => hy' (e.symm ▸ hct))
  refine ⟨B,hB,?_,hB.share hm hu.mem a.priv hyU hb hyp hz ho⟩
  intro w hw
  obtain ⟨hwt,hwu⟩ := mem_inter.mp hw
  exact hB.hit.keep hyU hb hwu (fun e => hy' (e ▸ hwt))

theorem Alternative.no_outside (a : Alternative M F T U P)
    (hm : MaximalSize F M) (hf : Uniform k F) (hu : Heavy M F T U)
    (hv : Heavy M F T V) (hne : U ≠ V)
    (hz : z ∈ P) (ho : z ∉ U) : z ∉ T ∧ z ∉ V := by
  obtain ⟨B,hB,hs,hb⟩ := a.separate hm hu hz ho
  have ht : z ∉ T := by
    intro hzt
    have tv : T ⊆ B := by
      intro t htt
      by_cases h : t = z
      · exact h.symm ▸ hb
      exact hs (mem_inter.mpr ⟨htt, hu.hit.symm.keep hzt ho htt h⟩)
    have htB : Touch V B := by
      apply close_of_size ((hf _ (hm.1 hv.mem)).trans (hf _ hB.mem).symm)
      intro i hi hin j hj hjn
      exact hv.hit.unique hi (fun t => hin (tv t)) hj (fun t => hjn (tv t))
    exact hne (hB.only _ hv.mem htB).symm
  refine ⟨ht,fun hZ => hne (hB.only _ hv.mem ?_).symm⟩
  apply close_of_size ((hf _ (hm.1 hv.mem)).trans (hf _ hB.mem).symm)
  have aux : ∀ i ∈ V, i ∉ B → i ∈ T ∧ i ∉ U := by
    intro i hi hin
    have hiT := hv.hit.keep hZ ht hi (fun e => hin (e.symm ▸ hb))
    exact ⟨hiT,fun t => hin (hs (mem_inter.mpr ⟨hiT,t⟩))⟩
  intro i hi hin j hj hjn
  exact hu.hit.symm.unique (aux i hi hin).1 (aux i hi hin).2 (aux j hj hjn).1 (aux j hj hjn).2

theorem Alternative.safe (a : Alternative M F T U P)
    (hm : MaximalSize F M) (hf : Uniform k F) (hu : Heavy M F T U)
    (hv : Heavy M F T V) (hne : U ≠ V) : ¬Touch P T := by
  have hc := (hf _ a.priv.mem).trans (hf _ (hm.1 hu.mem)).symm
  obtain ⟨z,hz,hzU⟩ := vanish hc (fun e => a.priv.out (e.symm ▸ hu.mem))
  obtain ⟨y,hy,hyT⟩ := hu.mark
  obtain ⟨c,hcU,hcT,hcP⟩ := a.miss
  have hyp := a.priv.hit.keep hcU hcP (mark_sub hy) (fun e => hyT (e.symm ▸ hcT))
  intro ht
  have he := ht.unique hz (a.no_outside hm hf hu hv hne hz hzU).1 hyp hyT
  exact hzU (he.symm ▸ mark_sub hy)

theorem Alternative.inclusion (a : Alternative M F T U P)
    (b : Alternative M F T V Q) (hm : MaximalSize F M) (hf : Uniform k F)
    (hu : Heavy M F T U) (hv : Heavy M F T V) (hne : U ≠ V)
    (hpq : Touch P Q) : T ∩ P ⊆ Q := by
  obtain ⟨y,hy,hyT⟩ := hu.mark
  obtain ⟨c,hcU,hcT,hcP⟩ := a.miss
  have hyU := mark_sub hy
  have hyp := a.priv.hit.keep hcU hcP hyU (fun e => hyT (e.symm ▸ hcT))
  have hyV : y ∉ V := fun t => hne (hm.2.1 U hu.mem V hv.mem
    (same_outside hu.hit hv.hit ((hf _ (hm.1 hu.mem)).trans (hf _ (hm.1 hv.mem)).symm) hyU hyT t))
  have hyQ : y ∉ Q := fun t => (b.no_outside hm hf hv hu hne.symm t hyV).2 hyU
  intro w hw
  obtain ⟨hwt,hwp⟩ := mem_inter.mp hw
  exact hpq.keep hyp hyQ hwp (fun e => hyT (e ▸ hwt))

theorem Alternative.conflict_label (a : Alternative M F T U P)
    (b : Alternative M F T V Q) (hm : MaximalSize F M) (hf : Uniform k F)
    (hu : Heavy M F T U) (hv : Heavy M F T V) (hne : U ≠ V)
    (hpq : Touch P Q) (hx : x ∈ T) (hn : x ∉ U) : x ∈ V ∧ x ∉ Q := by
  have hq : x ∉ Q := by
    intro hh
    have xP := b.inclusion a hm hf hv hu hne.symm hpq.symm (mem_inter.mpr ⟨hx,hh⟩)
    exact (a.no_outside hm hf hu hv hne xP hn).1 hx
  have hvx : x ∈ V := by
    by_contra ht
    apply hne
    refine hm.2.1 _ hu.mem _ hv.mem ?_
    apply close_of_size ((hf _ (hm.1 hu.mem)).trans (hf _ (hm.1 hv.mem)).symm)
    intro i hi hin j hj hjn
    have aux : ∀ z ∈ U, z ∉ V → z ∉ T := by
      intro z hz hV hT
      exact hn ((hv.hit.symm.unique hx ht hT hV).symm ▸ hz)
    exact hu.hit.unique hi (aux _ hi hin) hj (aux _ hj hjn)
  exact ⟨hvx,hq⟩

theorem Alternative.exclusive (a : Alternative M F T U P)
    (b : Alternative M F T V Q) (c : Alternative M F T W R)
    (hm : MaximalSize F M) (hf : Uniform k F) (hu : Heavy M F T U)
    (hv : Heavy M F T V) (hw : Heavy M F T W) (hne : U ≠ V) (hne' : U ≠ W)
    (hpq : Touch P Q) (hpr : Touch P R) (htF : T ∈ F) : V = W ∧ Q = R := by
  obtain ⟨y,hy,hyT⟩ := hu.mark
  have hs : T ≠ U := fun e => hyT (e.symm ▸ mark_sub hy)
  have ct := hf _ htF
  obtain ⟨x,hx,hxU⟩ := vanish (ct.trans (hf _ (hm.1 hu.mem)).symm) hs
  obtain ⟨v,hv1,hv2⟩ := vanish (ct.trans (hf _ (hm.1 hv.mem)).symm)
    (by intro eq; obtain ⟨z,hz,h⟩ := hv.mark; exact h (eq.symm ▸ mark_sub hz))
  have hvP := (b.conflict_label a hm hf hv hu hne.symm hpq.symm hv1 hv2)
  have hwv : v ∉ W := by
    obtain ⟨w,hw1,hw2⟩ := vanish (ct.trans (hf _ (hm.1 hw.mem)).symm)
      (by intro eq; obtain ⟨z,hz,h⟩ := hw.mark; exact h (eq.symm ▸ mark_sub hz))
    have hwP := c.conflict_label a hm hf hw hu hne'.symm hpr.symm hw1 hw2
    exact (a.priv.hit.unique hvP.1 hvP.2 hwP.1 hwP.2).symm ▸ hw2
  have eq : V = W := by
    refine hm.2.1 _ hv.mem _ hw.mem (touching_face ((hf _ (hm.1 hv.mem)).trans (hf _ (hm.1 hw.mem)).symm)
      (C:=T.erase v) ?_ (hv.hit.symm.side hv1 hv2) (hw.hit.symm.side hv1 hwv))
    rw [card_erase_of_mem hv1,ct,hf _ (hm.1 hv.mem)]
    have hh := card_pos.mpr (show T.Nonempty from ⟨_,hv1⟩)
    omega
  subst W
  have hp := a.conflict_label b hm hf hu hv hne hpq hx hxU
  have hp' := a.conflict_label c hm hf hu hw hne' hpr hx hxU
  exact ⟨rfl,b.priv.unique hm hv.mem c.priv hf (by have := hv.count; omega) hp.1 hp.2 hp'.2⟩
end Sauer
