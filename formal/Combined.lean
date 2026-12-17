import Ledger
/- The density theorem for arbitrary families on any ground type. -/
set_option autoImplicit false
open Finset
namespace Sauer.Joint
variable {α : Type*} [DecidableEq α] {F M : Family α} {U T : Finset α}
    {k : ℕ} {W : Finset α → Finset α} {f : Finset α → α → α}

theorem combine [Nonempty α]
    (k : ℕ) (hk : 3 ≤ k) (hm : MaximalSize F M) (hf : Uniform (k+1) F)
    (hg : 2*F.card ≤ (4+k*(k-1))*M.card) : Desired F M k := by
  classical
  by_contra bad
  obtain ⟨W,f,h⟩ := plans_exists hm hf
  let S := bundle M (low M F W)
  choose! u ud ua ub using endpoints hm hf f
  choose! v vd va vb using dummy hm hf hk h
  let D := (overlap F M).image u ∪ (safety M F).image v
  let E := D.filter (fun t => t.2 ∈ S)
  let B := D \ E
  have count : E.card + (∑ x ∈ S, charge B x) + 2*M.card +
        (∑ U ∈ M, credit M F U) ≤ F.card + 2*(blanks M F).card := by
    have e : B.card + E.card = D.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have d : D.card ≤ (overlap F M).card + (safety M F).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have Q := account hm
    have q := (debt B S).2
    omega
  have loop : ∀ a, (a,a) ∉ E := by
    intro a ha
    rcases mem_union.mp (mem_filter.mp ha).1 with hu|hv
    · obtain ⟨t,ht,eq⟩ := mem_image.mp hu
      exact ud t ht (by rw [eq])
    · obtain ⟨t,ht,eq⟩ := mem_image.mp hv
      exact vd t ht (by rw [eq])
  have every (P : Finset (Ticket α)) (sub : P ⊆ S)
      (ind : ∀ x ∈ P, ∀ y ∈ P, (x,y) ∉ E) :
      P.card < M.card ∧
        (∑ U ∈ M, credit M F U) + 3*P.card < 3*M.card + (charged B P).card := by
    have hpair : ∀ b : Ticket α × Ticket α, b ∈ D → b.1 ∉ P ∨ b.2 ∉ P := by
      rintro ⟨x,y⟩ hb
      by_cases h1 : x ∈ P
      · exact .inr (fun h2 => ind x h1 y h2 (mem_filter.mpr ⟨hb,sub h2⟩))
      exact .inl h1
    have pa : ∀ U ∈ M, Protected M F W f U (slice P U) := by
      intro U hu
      refine ⟨fun x hx => (mem_bundle.mp (sub (in_slice.mp hx))).2,?_⟩
      intro he
      have hh : U ∈ safety M F := mem_filter.mpr ⟨hu,he⟩
      have ok : ∀ a : Ticket α, (∃ x ∈ W U, a = (U,x)) → a ∉ P →
          ∃ x ∈ U, f U x ∉ slice P U := by
        rintro a ⟨x,hx,rfl⟩ hn
        refine ⟨x,(h U hu).sub hx,?_⟩
        rwa [(h U hu).identity _ hx,in_slice]
      exact (hpair (v U) (mem_union_right _ (mem_image_of_mem v hh))).elim
        (ok _ (va U hh)) (ok _ (vb U hh))
    have cover : Keeps F M f (slice P) (slice (charged B P)) := by
      intro T ht
      have huD : u T ∈ D := mem_union_left _ (mem_image_of_mem u ht)
      obtain ⟨U,hu,y,hy,inc,hcost,eq⟩ := ua T ht
      by_cases cut : (u T).1 ∈ P
      · obtain ⟨V,hv,z,hz,incV,eqV⟩ := ub T ht
        refine ⟨V,hv,z,hz,incV,?_⟩
        by_cases costly : Costed M F V z
        · rw [if_pos costly, in_slice]
          have eq' : (u T).2 = (V,z) := by
            rw [eqV]; simp only [tag,if_pos costly.1,id_eq]
          have out : (u T).2 ∉ S := by
            rw [eq']
            intro hz'
            have hh := (mem_bundle.mp hz').2
            rw [low,if_pos costly.1] at hh
            exact (mem_sdiff.mp hh).2 costly.2
          have inB : u T ∈ B := mem_sdiff.mpr ⟨huD,fun t => out (mem_filter.mp t).2⟩
          exact mem_image.mpr ⟨u T,mem_filter.mpr ⟨inB,cut⟩,eq'⟩
        · rw [if_neg costly, in_slice, ← eqV]
          exact (hpair (u T) huD).resolve_left (not_not.mpr cut)
      · refine ⟨U,hu,y,hy,inc,?_⟩
        rwa [if_neg hcost,in_slice,←eq]
    obtain ⟨p1,p2⟩ := spend hm hf h _ _ pa cover bad
    have le := slice_lower (show P ⊆ bundle M (low M F W) from sub)
    have le' := slice_upper (M:=M) (charged B P)
    omega
  obtain ⟨P,sub,ind,wt⟩ := weighted k hk (charge B) E loop S
  obtain ⟨Q,hq,saved⟩ := select_charge B P
  have hi := (every P sub ind).1
  have hj := (every Q (hq.trans sub) (fun x hx y hy => ind x (hq hx) y (hq hy))).2
  exact budget hk (low_count hm hf h) count hg hi (by omega) wt

end Sauer.Joint
