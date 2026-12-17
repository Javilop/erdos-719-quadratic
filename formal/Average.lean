import Counts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/- A permutation average applies a constant-weight code to any family,
   even on a smaller ground set. -/
set_option autoImplicit false
open Finset
namespace Sauer
variable {n N k : ℕ}

private theorem into_position {A B : Finset (Fin N)}
    (h : A.card = B.card) : ∃ p : Equiv.Perm (Fin N), A.map p.toEmbedding = B := by
  let e : {x // x ∈ A} ≃ {x // x ∈ B} := Finset.equivOfCardEq h
  let p := e.extendSubtype
  refine ⟨p,eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact e.extendSubtype_mem x hx
  · rw [card_map,h]

private theorem trans_map {A : Finset (Fin N)} (p q : Equiv.Perm (Fin N)) :
    (A.map p.toEmbedding).map q.toEmbedding =
      A.map (p.trans q).toEmbedding := by rw [map_map];rfl

private def cnt (C : Family (Fin N)) (A : Finset (Fin N))
    (p : Equiv.Perm (Fin N)) := if A.map p.toEmbedding ∈ C then 1 else (0 : ℕ)

private theorem flat (C : Family (Fin N)) {A B : Finset (Fin N)}
    (h : A.card = B.card) : (∑ p, cnt C A p) = (∑ p, cnt C B p) := by
  obtain ⟨p, hp⟩ := into_position h
  let u : Equiv.Perm (Equiv.Perm (Fin N)) :=
    ⟨fun q => p.trans q,fun q => p.symm.trans q,
      fun q => by ext; simp, fun q => by ext; simp⟩
  rw [← Equiv.sum_comp u (cnt C A),← hp]
  exact sum_congr rfl fun q _ => by simp only [cnt,u,Equiv.coe_fn_mk,trans_map]

private theorem all_count (C : Family (Fin N)) (hc : Uniform k C)
    (p : Equiv.Perm (Fin N)) :
    ∑ A ∈ (univ : Finset (Fin N)).powersetCard k, cnt C A p = C.card := by
  let T := (univ : Finset (Fin N)).powersetCard k
  let E := T.filter fun A => A.map p.toEmbedding ∈ C
  have eq : E.image (map p.toEmbedding) = C := by
    ext A
    constructor
    · intro h
      obtain ⟨B,hb,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hb).2
    · intro h
      let B := A.map p.symm.toEmbedding
      have hb : B.map p.toEmbedding = A := by
        ext t; simp [B]
      exact mem_image.mpr ⟨B,mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _,by rw [show B = _ from rfl,card_map,hc _ h]⟩,hb ▸ h⟩,hb⟩
  have hcnt : E.card = C.card := by
    conv_rhs => rw [← eq,card_image_of_injective _ (map_injective _)]
  simpa only [cnt, ← sum_filter,sum_const,smul_eq_mul,mul_one] using hcnt

private theorem maps_contact {A B : Finset (Fin n)} (e : Fin n ↪ Fin N) (h : Touch A B) :
    Touch (A.map e) (B.map e) := by
  simpa only [Touch,← map_sdiff,card_map] using h

theorem code_bound {F M : Family (Fin n)} {C : Family (Fin N)}
    (hn : n ≤ N) (hf : Uniform k F) (hm : MaximalSize F M)
    (hc : Uniform k C) (hp : Packed C) :
    C.card * F.card ≤ N.choose k * M.card := by
  classical
  by_cases h0 : F = ∅
  · simp [h0]
  obtain ⟨W,hw⟩ := nonempty_iff_ne_empty.mpr h0
  let e : Fin n ↪ Fin N := (Fin.castLEOrderEmb hn).toEmbedding
  let a := ∑ p, cnt C (W.map e) p
  let L := Fintype.card (Equiv.Perm (Fin N))
  have hl : 0 < L := Fintype.card_pos
  have ha : N.choose k * a = L * C.card := by
    let T := (univ : Finset (Fin N)).powersetCard k
    have hcT : T.card = N.choose k := by simp [T, card_powersetCard]
    calc
      _ = ∑ _A ∈ T, a := by rw [sum_const,smul_eq_mul,hcT]
      _ = ∑ A ∈ T, ∑ p, cnt C A p := by
        exact sum_congr rfl fun A hA => flat C (by
          rw [card_map,hf _ hw,(mem_powersetCard.mp hA).2])
      _ = _ := by
        rw [sum_comm]
        simp only [T,all_count C hc,sum_const,smul_eq_mul,card_univ,L]
  have cost (p : Equiv.Perm (Fin N)) : ∑ A ∈ F, cnt C (A.map e) p ≤ M.card := by
    let Z := F.filter fun A => (A.map e).map p.toEmbedding ∈ C
    have hZ : Packed Z := by
      intro A hA B hB h
      have xy := hp _ (mem_filter.mp hA).2 _ (mem_filter.mp hB).2
        (maps_contact p.toEmbedding (maps_contact e h))
      exact map_inj.mp (map_inj.mp xy)
    have h' := hm.2.2 Z (filter_subset _ _) hZ
    simpa only [cnt,← sum_filter,sum_const,smul_eq_mul,mul_one] using h'
  have small : F.card*a ≤ L*M.card := by
    calc
      _ = ∑ _A ∈ F, a := by simp
      _ = ∑ A ∈ F, ∑ p, cnt C (A.map e) p :=
        sum_congr rfl (fun A hA => flat C (by rw [card_map,card_map,hf _ hw,hf _ hA]))
      _ ≤ _ := by
        rw [sum_comm]
        simpa only [sum_const,smul_eq_mul,card_univ,L] using
          sum_le_sum (s:=univ) (f:=fun p => ∑ A ∈ F, cnt C (A.map e) p)
            (g:=fun _ => M.card) (fun p _ => cost p)
  apply Nat.le_of_mul_le_mul_left _ hl
  calc
    _ = (L*C.card)*F.card := by ring
    _ = N.choose k*(F.card*a) := by rw [← ha];ring
    _ ≤ _ := by rw [Nat.mul_left_comm L];exact Nat.mul_le_mul_left _ small
end Sauer
