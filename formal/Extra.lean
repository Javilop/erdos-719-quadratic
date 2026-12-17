import Code14
import Average
import Frontier

/- Certification of the finite code and application by averaging. -/
set_option autoImplicit false
open Finset
namespace Sauer.Fourteen

theorem member {a : ℕ} {x : Fin 14} :
    x ∈ block a ↔ a.testBit x.val = true := by
  simp [block,points]

theorem separated {a b : ℕ} (h : apart a b = true) :
    ¬Touch (block a) (block b) := by
  let L := (points a).filter fun i => !(b.testBit i.val)
  have he : block a \ block b = L.toFinset := by
    ext x; simp [member,L,points,and_comm]
  have hl : L.Nodup := List.Nodup.filter _ (List.Nodup.filter _ (List.nodup_finRange _))
  have hs : 1 < L.length := of_decide_eq_true h
  intro t
  have hh := t.1
  rw [he,List.toFinset_card_of_nodup hl] at hh
  omega

theorem sound (L : List ℕ) (h : valid L = true) :
    Uniform 6 (L.map block).toFinset ∧ Packed (L.map block).toFinset ∧
    (L.map block).toFinset.card = L.length := by
  induction L with
  | nil => simp [Uniform,Packed]
  | cons a L ih =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
    obtain ⟨⟨hs,ha⟩,ht⟩ := h
    obtain ⟨un,pack,sz⟩ := ih ht
    let C := (L.map block).toFinset
    have sep : ∀ B ∈ C, ¬Touch (block a) B := by
      intro B hb
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact separated (ha y hy)
    have hne : block a ∉ C := fun t => sep _ t (self_touch _)
    have hc : (block a).card = 6 := by
      unfold block
      rw [List.toFinset_card_of_nodup (show (points a).Nodup from
        List.Nodup.filter _ (List.nodup_finRange _))]
      exact hs
    rw [List.map_cons,List.toFinset_cons]
    refine ⟨?_,?_,?_⟩
    · intro B hb
      rcases mem_insert.mp hb with rfl|t
      · exact hc
      · exact un _ t
    · intro B hb D hd e
      rcases mem_insert.mp hb with rfl|t <;> rcases mem_insert.mp hd with rfl|s
      · rfl
      · exact (sep _ s e).elim
      · exact (sep _ t e.symm).elim
      · exact pack _ t _ s e
    · rw [card_insert_of_notMem hne,sz,List.length_cons]

theorem pure {n : ℕ} (hn : n ≤ 14) {F M : Family (Fin n)}
    (hf : Uniform 6 F) (hm : MaximalSize F M) : Desired F M 5 := by
  by_cases hz : n = 0
  · have he : F = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A ha
      have h' := card_le_univ A
      rw [hf _ ha,Fintype.card_fin] at h'
      omega
    subst F
    exact ⟨∅,by simp [Uniform],by simp [Covers],by simp⟩
  let : NeZero n := ⟨hz⟩
  obtain ⟨un,pack,sz⟩ := sound words correct
  have cb := code_bound hn hf hm un pack
  rw [sz,size,show Nat.choose 14 6 = 3003 by decide] at cb
  apply Joint.combine 5 (by decide) hm hf
  omega

end Sauer.Fourteen
namespace Sauer

/-- All 5-uniform hypergraphs on at most fourteen vertices. -/
theorem erdos_719_five :
    ∀ n : ℕ, n ≤ 14 → ∀ H : Finset (Finset (Fin n)),
    H.IsUniform 5 → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition 5 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n 5 6 := by
  intro n hn H h
  exact erdos_719_of_cover h (fun _ _ hf hm => Fourteen.pure hn hf hm)

end Sauer
