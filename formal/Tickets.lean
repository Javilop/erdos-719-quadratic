import Packing
/- Two omitted marked faces share a replacement. A ticket either omits an
   unmarked face or omits a pair of marked faces and buys the replacement. -/
set_option autoImplicit false
open Finset
namespace Sauer
variable {α : Type*} [DecidableEq α] {F M : Family α} {U S A W C : Finset α}
    {k : ℕ}

def Pays (C : Family α) (U : Finset α) := ∃ E ∈ C, E ⊆ U

omit [DecidableEq α] in
theorem Pays.mono {C C' : Family α} (h : Pays C U) (s : C ⊆ C') : Pays C' U := by
  obtain ⟨E,hE,hEU⟩ := h
  exact ⟨E,s hE,hEU⟩

structure Policy (F M : Family α) (k : ℕ) (U S A W : Finset α) (f : α → α) : Prop where
  sub : W ⊆ S
  count : W.card + (A.card+1)/2 = S.card
  image : ∀ x ∈ S, f x ∈ S
  identity : ∀ x ∈ W, f x = x
  free : ∀ x ∈ S, x ∉ A → x ∈ W
  fixed : A.card % 2 = 1 → ∃ x ∈ S, f x ∉ W
  pay : ∀ Y : Finset α, ∃ C : Family α, Uniform k C ∧ C.card + (W ∩ Y).card ≤ S.card ∧
    (∀ x ∈ S, f x ∉ W ∩ Y → U.erase x ∈ C) ∧
    ∀ x ∈ S, ∀ P, Private M F U P → x ∉ P → Pays C P

private theorem base_policy (hu : U.card = k+1) (hs : S ⊆ U)
    (ha : A = S ∩ marks M F U) (h1 : A.card ≤ 1) :
    Policy F M k U S A (S \ A) id := by
  refine ⟨sdiff_subset, ?_, fun _ h => h, fun _ _ => rfl,
    fun _ h hn => mem_sdiff.mpr ⟨h,hn⟩, ?_, ?_⟩
  · have ee := card_sdiff_add_card_eq_card (show A ⊆ S by rw [ha]; exact inter_subset_left)
    omega
  · intro h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    exact ⟨x, (mem_inter.mp (ha ▸ hx)).1,fun t => (mem_sdiff.mp t).2 hx⟩
  · intro Y
    let D := (S \ A) ∩ Y
    let C := (S \ D).image (fun x => U.erase x)
    refine ⟨C,?_,?_,?_,?_⟩
    · intro E he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      rw [card_erase_of_mem (hs (mem_sdiff.mp hx).1), hu, Nat.add_sub_cancel]
    · have hD : D ⊆ S := inter_subset_left.trans sdiff_subset
      exact (Nat.add_le_add_right card_image_le _).trans_eq (card_sdiff_add_card_eq_card hD)
    · intro x hx hn
      exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,hn⟩,rfl⟩
    · intro x hx P hp hn
      have hA : x ∈ A := ha.symm ▸ mem_inter.mpr ⟨hx,marked.mpr ⟨hs hx,P,hp,hn⟩⟩
      have nx : x ∉ D := fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 hA
      exact ⟨U.erase x,mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,nx⟩,rfl⟩,hp.hit.side (hs hx) hn⟩

private theorem pay_two (hm : MaximalSize F M) (hf : Uniform (k+1) F)
    (hu : U ∈ M) {x y : α} (hx : x ∈ marks M F U) (hy : y ∈ marks M F U)
    (hne : x ≠ y) (drop : Prop) [Decidable drop] :
    ∃ B : Family α, Uniform k B ∧ (if drop then B.card ≤ 1 else B.card ≤ 2) ∧
      (¬drop → U.erase x ∈ B ∧ U.erase y ∈ B) ∧
      ∀ P, Private M F U P → (x ∉ P ∨ y ∉ P) → Pays B P := by
  classical
  by_cases h : drop
  · obtain ⟨hxU,P,hp,hxP⟩ := marked.mp hx
    obtain ⟨hyU,Q,hq,hyQ⟩ := marked.mp hy
    have big : 2 ≤ (marks M F U).card := one_lt_card.mpr ⟨x,hx,y,hy,hne⟩
    obtain ⟨E,he,h1,h2⟩ := (hp.meet hm hu hq).common (hf _ hp.mem)
    refine ⟨{E}, ?_, by simp [h], fun hd => False.elim (hd h), ?_⟩
    · simpa [Uniform] using he
    · intro R hr ho
      rcases ho with t|t
      · rw [hr.unique hm hu hp hf big hxU t hxP]
        exact ⟨E,mem_singleton_self _,h1⟩
      · rw [hr.unique hm hu hq hf big hyU t hyQ]
        exact ⟨E,mem_singleton_self _,h2⟩
  · refine ⟨{U.erase x, U.erase y}, ?_, ?_, by simp, ?_⟩
    · intro E he
      rcases mem_insert.mp he with t|t
      · rw [t,card_erase_of_mem (mark_sub hx), hf _ (hm.1 hu), Nat.add_sub_cancel]
      · rw [mem_singleton.mp t,card_erase_of_mem (mark_sub hy), hf _ (hm.1 hu), Nat.add_sub_cancel]
    · rw [if_neg h]
      exact (card_insert_le _ _).trans (by simp)
    · intro P hp ho
      rcases ho with t|t
      · exact ⟨U.erase x,by simp,hp.hit.side (mark_sub hx) t⟩
      · exact ⟨U.erase y,by simp,hp.hit.side (mark_sub hy) t⟩

theorem policies (hm : MaximalSize F M) (hf : Uniform (k+1) F)
    (hu : U ∈ M) (S : Finset α) (hs : S ⊆ U) :
    ∃ W f, Policy F M k U S (S ∩ marks M F U) W f := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let A := S ∩ marks M F U
    by_cases small : A.card ≤ 1
    · exact ⟨_,_,base_policy (hf _ (hm.1 hu)) hs rfl small⟩
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (lt_of_not_ge small)
    obtain ⟨xs,xm⟩ := mem_inter.mp hx
    obtain ⟨ys,ym⟩ := mem_inter.mp hy
    let T := (S.erase x).erase y
    have tst : T ⊂ S := ⟨(erase_subset _ _).trans (erase_subset _ _),
      fun h => notMem_erase x S (mem_of_mem_erase (h xs))⟩
    have xt : x ∉ T := fun h => notMem_erase x S (mem_of_mem_erase h)
    have yt : y ∉ T := notMem_erase _ _
    have ts : T.card + 2 = S.card := by
      have hsy := mem_erase.mpr ⟨hne.symm,ys⟩
      have h1 := card_pos.mpr (show S.Nonempty from ⟨_,xs⟩)
      have h2 := card_pos.mpr (show (S.erase x).Nonempty from ⟨_,hsy⟩)
      unfold T
      rw [card_erase_of_mem hsy,card_erase_of_mem xs]
      rw [card_erase_of_mem xs] at h2
      omega
    let B := T ∩ marks M F U
    have tb : B.card + 2 = A.card := by
      have he : B = (A.erase x).erase y := by
        ext u; simp [A,B,T]
      rw [he,card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hy⟩),card_erase_of_mem hx]
      omega
    obtain ⟨W,f,d⟩ := ih T tst (tst.1.trans hs)
    have wx : x ∉ W := fun hw => xt (d.sub hw)
    let g : α → α := fun z => if z ∈ T then f z else x
    have gt : ∀ z ∈ T, g z = f z := fun _ h => if_pos h
    have split : ∀ z ∈ S, z ∈ T ∨ z = x ∨ z = y := by
      intro z hz
      by_cases ze : z = x
      · exact .inr (.inl ze)
      by_cases zf : z = y
      · exact .inr (.inr zf)
      exact .inl (mem_erase.mpr ⟨zf,mem_erase.mpr ⟨ze,hz⟩⟩)
    have gx : g x = x := if_neg xt
    have gy : g y = x := if_neg yt
    refine ⟨insert x W,g,⟨insert_subset xs (d.sub.trans tst.1),?_,?_,?_,?_,?_,?_⟩⟩
    · rw [card_insert_of_notMem wx]
      have ht : W.card + (B.card+1)/2 = T.card := d.count
      change W.card + 1 + (A.card+1)/2 = S.card
      omega
    · intro z hz
      rcases split _ hz with h|rfl|rfl
      · rw [gt _ h];exact tst.1 (d.image _ h)
      · rwa [gx]
      · rwa [gy]
    · intro z hz
      rcases mem_insert.mp hz with rfl|h
      · exact gx
      · rw [gt _ (d.sub h),d.identity _ h]
    · intro z hz hn
      rcases split _ hz with ht|rfl|rfl
      · exact mem_insert_of_mem (d.free _ ht (fun h => hn (mem_inter.mpr ⟨hz,(mem_inter.mp h).2⟩)))
      · exact mem_insert_self _ _
      · exact False.elim (hn hy)
    · intro h
      change A.card % 2 = 1 at h
      obtain ⟨z,hz,nz⟩ := d.fixed (show B.card % 2 = 1 by omega)
      refine ⟨z,tst.1 hz,?_⟩
      rw [gt _ hz]
      intro h'
      exact (mem_insert.mp h').elim (fun e => xt (e ▸ d.image _ hz)) nz
    · intro Y
      obtain ⟨R,hr,cr,fr,pr⟩ := d.pay Y
      obtain ⟨J,hj,cj,fj,pj⟩ := pay_two hm hf hu xm ym hne (x ∈ Y)
      have xJ : ∀ z ∈ S, z ∉ T → g z = x := fun z _ h => if_neg h
      refine ⟨J ∪ R,?_,?_,?_,?_⟩
      · intro L hl
        exact (mem_union.mp hl).elim (hj L) (hr L)
      · have hle := card_union_le J R
        by_cases hit : x ∈ Y
        · rw [if_pos hit] at cj
          have eq : insert x W ∩ Y = insert x (W ∩ Y) := by
            ext; simp [hit]
          rw [eq,card_insert_of_notMem (fun h => wx (mem_inter.mp h).1)]
          omega
        · rw [if_neg hit] at cj
          have eq : insert x W ∩ Y = W ∩ Y := by ext; simp [hit]
          rw [eq]; omega
      · intro z hz hn
        by_cases ht : z ∈ T
        · apply mem_union_right
          apply fr _ ht
          rw [gt _ ht] at hn
          exact fun hv => hn (mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hv).1,(mem_inter.mp hv).2⟩)
        · rw [xJ _ hz ht] at hn
          have miss := fj (fun hv => hn (mem_inter.mpr ⟨mem_insert_self _ _,hv⟩))
          apply mem_union_left
          rcases split _ hz with h|h|h
          · exact False.elim (ht h)
          · exact h.symm ▸ miss.1
          · exact h.symm ▸ miss.2
      · intro z hz P hp hn
        rcases split _ hz with h|h|h
        · exact (pr _ h P hp hn).mono subset_union_right
        · exact (pj P hp (.inl (h ▸ hn))).mono subset_union_left
        · exact (pj P hp (.inr (h ▸ hn))).mono subset_union_left
end Sauer
