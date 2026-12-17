import Reserve
/- Each multiple contact supplies one ordered pair only. Its first
   endpoint is an ordinary choice. Its second may be a reserved mark. -/
set_option autoImplicit false
open Finset
namespace Sauer.Joint
variable {α : Type*} [DecidableEq α] {F M : Family α} {U T : Finset α}
    {k : ℕ} {W : Finset α → Finset α} {f : Finset α → α → α}

noncomputable def safety (M F : Family α) :=
  M.filter fun U => (marks M F U).card = 0 ∨ (marks M F U).card = 2

noncomputable def blanks (M F : Family α) :=
  M.filter fun U => (marks M F U).card = 0

def Endpoint (M F : Family α) (f : Finset α → α → α)
    (T : Finset α) (a : Ticket α) :=
  ∃ U ∈ M, ∃ y ∈ U, U.erase y ⊆ T ∧ a = (U,tag M F f U y)

theorem endpoints (hm : MaximalSize F M) (hf : Uniform (k+1) F)
    (f : Finset α → α → α) (T : Finset α) (ht : T ∈ overlap F M) :
    ∃ b : Ticket α × Ticket α, b.1 ≠ b.2 ∧
      (∃ U ∈ M, ∃ y ∈ U, U.erase y ⊆ T ∧ ¬Costed M F U y ∧
        b.1 = (U,tag M F f U y)) ∧ Endpoint M F f T b.2 := by
  classical
  obtain ⟨htf,htm,hp⟩ := mem_overlap.mp ht
  have hc := long_contact hm htf htm hp
  have H : ¬ (∀ U ∈ contacts M T, Heavy M F T U) := no_heavy hm hf htf hc
  push Not at H
  obtain ⟨U,hu,hN⟩ := H
  obtain ⟨hu1,hu2⟩ := in_contact.mp hu
  obtain ⟨V,hv⟩ := card_pos.mp (show 0 < ((contacts M T).erase U).card by
    rw [card_erase_of_mem hu]; omega)
  obtain ⟨hne,hV⟩ := mem_erase.mp hv
  obtain ⟨hv1,hv2⟩ := in_contact.mp hV
  obtain ⟨x,hx,hxt⟩ := vanish ((hf _ (hm.1 hu1)).trans (hf _ htf).symm)
    (fun e => htm (e ▸ hu1))
  obtain ⟨y,hy,hyt⟩ := vanish ((hf _ (hm.1 hv1)).trans (hf _ htf).symm)
    (fun e => htm (e ▸ hv1))
  exact ⟨((U,tag M F f U x),(V,tag M F f V y)),fun e => hne (Prod.mk.inj e).1.symm,
    ⟨U,hu1,x,hx,hu2.side hx hxt,fun t => hN ⟨hu1,hu2,⟨x,t.2,hxt⟩,t.1⟩,rfl⟩,
    ⟨V,hv1,y,hy,hv2.side hy hyt,rfl⟩⟩

theorem dummy (hm : MaximalSize F M) (hf : Uniform (k+1) F) (hk : 3 ≤ k)
    (h : Plans F M k W f) (U : Finset α) (hu : U ∈ safety M F) :
    ∃ b : Ticket α × Ticket α,
       b.1 ≠ b.2 ∧ (∃ x ∈ W U, b.1 = (U,x)) ∧ ∃ x ∈ W U, b.2 = (U,x) := by
  obtain ⟨huM,he⟩ := mem_filter.mp hu
  have hw := (h U huM).count
  have hc := hf U (hm.1 huM)
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (W U).card by omega)
  exact ⟨((U,x),(U,y)),fun e => hxy (Prod.mk.inj e).2,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩

theorem low_count (hm : MaximalSize F M) (hf : Uniform (k+1) F)
    (h : Plans F M k W f) :
    (bundle M (low M F W)).card + (∑ U ∈ M, credit M F U) =
      k * M.card + (blanks M F).card := by
  have z : (blanks M F).card = ∑ U ∈ M,
      if (marks M F U).card = 0 then 1 else 0 := by
    rw [← sum_filter];simp [blanks]
  have p : k*M.card = ∑ _U ∈ M, k := by simp [Nat.mul_comm]
  rw [size_bundle, z, p, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro U hu
  have hc := hf _ (hm.1 hu)
  have hc1 := (h U hu).count
  have hc2 := card_sdiff_add_card_eq_card (show marks M F U ⊆ U from mark_sub)
  unfold low credit
  split_ifs <;> omega

theorem account (hm : MaximalSize F M) :
    (overlap F M).card + (safety M F).card + 2*M.card + (∑ U ∈ M, credit M F U) ≤
      F.card + 2*(blanks M F).card := by
  have z : (blanks M F).card = ∑ U ∈ M,
      if (marks M F U).card = 0 then 1 else 0 := by
    rw [← sum_filter];simp [blanks]
  have d : (safety M F).card = ∑ U ∈ M,
      if (marks M F U).card = 0 ∨ (marks M F U).card = 2 then 1 else 0 := by
    rw [← sum_filter];simp [safety]
  have e : (evenSites F M).card = ∑ U ∈ M,
      if (marks M F U).card % 2 = 0 then 1 else 0 := by
    rw [← sum_filter];simp [evenSites]
  have p : 2*M.card = ∑ _U ∈ M, (2:ℕ) := by simp [Nat.mul_comm]
  have diff : (safety M F).card + 2*M.card + (∑ U ∈ M, credit M F U) =
      (evenSites F M).card + 2*total F M + 2*(blanks M F).card := by
    unfold total
    rw [z,d,e,p,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro U _
    unfold fee credit
    split_ifs <;> omega
  have hh := room hm
  omega
end Sauer.Joint
