import Counts
import Mathlib.Algebra.BigOperators.Ring.Finset
/- At sites with at least three marks, wait for the other choices and pair
   the marks that are still available. -/
set_option autoImplicit false
open Finset
namespace Sauer.Joint
variable {α : Type*} [DecidableEq α] {F M : Family α} {U T : Finset α}
    {k : ℕ} {W : Finset α → Finset α} {f : Finset α → α → α}

noncomputable def low (M F : Family α) (W : Finset α → Finset α) (U : Finset α) :=
  if 3 ≤ (marks M F U).card then U \ marks M F U else W U

noncomputable def tag (M F : Family α) (f : Finset α → α → α) (U : Finset α) :=
  if 3 ≤ (marks M F U).card then id else f U

noncomputable def credit (M F : Family α) (U : Finset α) :=
  if 3 ≤ (marks M F U).card then (marks M F U).card - 1 else 0

def Costed (M F : Family α) (U : Finset α) (x : α) : Prop :=
  3 ≤ (marks M F U).card ∧ x ∈ marks M F U

open scoped Classical in
structure LocalPay (F M : Family α) (k : ℕ) (g : α → α) (U L R : Finset α)
    (gain : ℕ) : Prop where
  ok : ∃ C : Family α, Uniform k C ∧ Pays C U ∧
      (∀ P, Private M F U P → Pays C P) ∧
      (∀ x ∈ U, (if Costed M F U x then x ∈ R else g x ∉ L) → U.erase x ∈ C) ∧
      C.card + L.card + gain ≤ k+1

private theorem flex (hm : MaximalSize F M) (hf : Uniform (k+1) F)
    (hu : U ∈ M) (L R : Finset α) (hd : 3 ≤ (marks M F U).card)
    (hs : L ⊆ U \ marks M F U) :
    ∃ a : ℕ, (marks M F U).card - 1 ≤ 3*a + R.card ∧
      LocalPay F M k id U L R a := by
  classical
  let A := marks M F U
  have hh : A ⊆ U := mark_sub
  obtain ⟨B,hB,sz⟩ := le_card_iff_exists_subset_card.mp
      (min_le_right (A.card-1) (A \ R).card)
  have sBA := hB.trans sdiff_subset
  have sBU := sBA.trans hh
  have e : B ∩ marks M F U = B := inter_eq_left.mpr sBA
  obtain ⟨V,u,h⟩ := policies hm hf hu B sBU
  rw [e] at h
  have bound : A.card-1 ≤ 3*V.card+R.card := by
    have hc : V.card + (B.card+1)/2 = B.card := h.count
    have h1 := card_sdiff_add_card_inter A R
    have h2 := card_le_card (show A ∩ R ⊆ R from inter_subset_right)
    change 3 ≤ A.card at hd
    omega
  obtain ⟨C,hc,size,_,priv⟩ := h.pay V
  rw [inter_self] at size
  let K := U \ (B ∪ L)
  let E := K.image U.erase
  have inc : ∀ x ∈ U, x ∉ B → x ∉ L → U.erase x ∈ C ∪ E := by
    intro x hx hn hL
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr
      ⟨hx,fun t => (mem_union.mp t).elim hn hL⟩))
  have noL : ∀ x ∈ A, x ∉ L := fun x hx h1 => (mem_sdiff.mp (hs h1)).2 hx
  have dis : Disjoint B L := disjoint_left.mpr fun x hx => noL x (sBA hx)
  have lt : B.card < A.card := by change 3 ≤ A.card at hd; omega
  obtain ⟨x,hx,hxB⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨V.card,bound,⟨C ∪ E,?_,⟨_,inc x (hh hx) hxB (noL _ hx),erase_subset _ _⟩,?_,?_,?_⟩⟩
  · intro X hX
    rcases mem_union.mp hX with t|t
    · exact hc _ t
    obtain ⟨y,hy,rfl⟩ := mem_image.mp t
    rw [card_erase_of_mem (mem_sdiff.mp hy).1,hf _ (hm.1 hu),Nat.add_sub_cancel]
  · intro P hp
    obtain ⟨y,hy,hyP⟩ := vanish ((hf _ (hm.1 hu)).trans (hf _ hp.mem).symm)
      (fun e => hp.out (e ▸ hu))
    by_cases hby : y ∈ B
    · exact (priv y hby P hp hyP).mono subset_union_left
    have hya : y ∈ A := marked.mpr ⟨hy,P,hp,hyP⟩
    exact ⟨_,inc y hy hby (noL _ hya),hp.hit.side hy hyP⟩
  · intro y hy hr
    by_cases hya : y ∈ A
    · rw [if_pos (show Costed M F U y from ⟨hd,hya⟩)] at hr
      exact inc y hy (fun t => (mem_sdiff.mp (hB t)).2 hr) (noL _ hya)
    rw [if_neg (show ¬Costed M F U y from fun t => hya t.2)] at hr
    exact inc y hy (fun t => hya (sBA t)) hr
  · have hc1 : K.card + (B ∪ L).card = U.card :=
      card_sdiff_add_card_eq_card (union_subset sBU (hs.trans sdiff_subset))
    rw [card_union_of_disjoint dis,hf _ (hm.1 hu)] at hc1
    have hc2 : E.card ≤ K.card := card_image_le
    have hc3 := card_union_le C E
    omega

def Protected (M F : Family α) (W : Finset α → Finset α) (f : Finset α → α → α)
    (U L : Finset α) : Prop :=
  L ⊆ low M F W U ∧
  ((marks M F U).card = 0 ∨ (marks M F U).card = 2 →
    ∃ x ∈ U, f U x ∉ L)

theorem local_pay (hm : MaximalSize F M) (hf : Uniform (k+1) F)
    (hu : U ∈ M) (h : Plans F M k W f) (L R : Finset α)
    (p : Protected M F W f U L) :
    ∃ a : ℕ, credit M F U ≤ 3*a + R.card ∧
      LocalPay F M k (tag M F f U) U L R a := by
  classical
  obtain ⟨hl,he⟩ := p
  unfold tag credit
  by_cases hd : 3 ≤ (marks M F U).card
  · rw [if_pos hd,if_pos hd]
    exact flex hm hf hu L R hd (by simpa only [low,if_pos hd] using hl)
  rw [if_neg hd,if_neg hd]
  have sub : L ⊆ W U := by simpa only [low,if_neg hd] using hl
  obtain ⟨C,hc,size,localpay,privatepay⟩ := (h U hu).pay L
  rw [inter_eq_right.mpr sub] at size localpay
  have keep : ∃ x ∈ U, f U x ∉ L := by
    by_cases hodd : (marks M F U).card % 2 = 1
    · obtain ⟨x,hx,hxW⟩ := (h U hu).fixed hodd
      exact ⟨x,hx,fun t => hxW (sub t)⟩
    exact he (by omega)
  obtain ⟨x,hx,hxL⟩ := keep
  refine ⟨0,Nat.zero_le _,⟨C,hc,⟨_,localpay x hx hxL,erase_subset _ _⟩,?_,?_,?_⟩⟩
  · intro P hp
    obtain ⟨y,hy,hyP⟩ := vanish ((hf _ (hm.1 hu)).trans (hf _ hp.mem).symm)
      (fun e => hp.out (e ▸ hu))
    exact privatepay y hy _ hp hyP
  · intro y hy ht
    rw [if_neg (show ¬Costed M F U y from fun t => hd t.1)] at ht
    exact localpay y hy ht
  · simpa only [hf _ (hm.1 hu), Nat.add_zero] using size

open scoped Classical in
def Keeps (F M : Family α) (f : Finset α → α → α) (L R : Finset α → Finset α) :=
  ∀ T ∈ overlap F M, ∃ U ∈ M, ∃ y ∈ U, U.erase y ⊆ T ∧
    (if Costed M F U y then y ∈ R U else tag M F f U y ∉ L U)

theorem spend (hm : MaximalSize F M) (hf : Uniform (k+1) F)
    (h : Plans F M k W f) (L R : Finset α → Finset α)
    (p : ∀ U ∈ M, Protected M F W f U (L U))
    (ok : Keeps F M f L R) (bad : ¬Desired F M k) :
    (∑ U ∈ M, (L U).card) < M.card ∧
    (∑ U ∈ M, credit M F U) + 3 * (∑ U ∈ M, (L U).card) <
      3 * M.card + (∑ U ∈ M, (R U).card) := by
  classical
  choose! a ha hh using fun U hu => local_pay hm hf hu h (L U) (R U) (p U hu)
  choose! C cu co cp cs ct using fun U hu => (hh U hu).ok
  let G := M.biUnion C
  have larger : ∀ U ∈ M, C U ⊆ G := fun U hu _ hb => mem_biUnion.mpr ⟨U,hu,hb⟩
  have too : k * M.card < G.card := by
    by_contra! hle
    apply bad
    refine ⟨G,?_,?_,hle⟩
    · intro E he
      obtain ⟨U,hu,hc⟩ := mem_biUnion.mp he
      exact cu U hu _ hc
    · intro T ht
      by_cases htm : T ∈ M
      · exact (co T htm).mono (larger T htm)
      by_cases hp : ∃ U ∈ M, Private M F U T
      · obtain ⟨U,hu,t⟩ := hp
        exact (cp U hu T t).mono (larger U hu)
      obtain ⟨U,hu,y,hy,inc,hn⟩ := ok T (mem_overlap.mpr
        ⟨ht,htm,fun U hu h' => hp ⟨U,hu,h'⟩⟩)
      exact ⟨_,larger U hu (cs U hu _ hy hn),inc⟩
  have cg : G.card ≤ ∑ U ∈ M, (C U).card := card_biUnion_le
  have hh1 := sum_le_sum (s:=M) (f:=fun U => credit M F U)
      (g:=fun U => 3 * a U+(R U).card) ha
  have hh2 := sum_le_sum (s:=M) (f:=fun U => (C U).card + (L U).card + a U)
      (g:=fun _ => k+1) ct
  rw [sum_add_distrib,← Finset.mul_sum] at hh1
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm M.card,add_mul,one_mul] at hh2
  omega
end Sauer.Joint
