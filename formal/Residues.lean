import Counts
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/- Graham–Sloane colouring by the sum of the labels. -/
set_option autoImplicit false
open Finset
namespace Sauer
variable {n k : ℕ} {F M : Family (Fin n)}

theorem residue_bound [NeZero n] (hf : Uniform k F) (hm : MaximalSize F M) :
    F.card ≤ n*M.card := by
  let c := fun A : Finset (Fin n) => ∑ x ∈ A, x
  let part := fun a => F.filter fun A => c A = a
  have hp : ∀ a, Packed (part a) := by
    intro a U hu V hv ht
    obtain ⟨huF,huC⟩ := mem_filter.mp hu
    obtain ⟨hvF,hvC⟩ := mem_filter.mp hv
    by_contra hn
    have eq := (hf _ huF).trans (hf _ hvF).symm
    obtain ⟨x,hx,hxV⟩ := vanish eq hn
    obtain ⟨y,hy,hyU⟩ := vanish eq.symm (Ne.symm hn)
    have e : U.erase x = V.erase y := by
      apply Subset.antisymm
      · intro w hw
        exact mem_erase.mpr ⟨fun h => hyU (h ▸ mem_of_mem_erase hw), ht.side hx hxV hw⟩
      · intro w hw
        exact mem_erase.mpr ⟨fun h => hxV (h ▸ mem_of_mem_erase hw), ht.symm.side hy hyU hw⟩
    have hsum : ∑ x ∈ U, x = ∑ x ∈ V, x := huC.trans hvC.symm
    rw [← add_sum_erase U (fun x => x) hx, ← add_sum_erase V (fun y => y) hy,e] at hsum
    have he : x = y := add_right_cancel hsum
    exact hxV (he.symm ▸ hy)
  have sun : F ⊆ univ.biUnion part := fun A ha =>
    mem_biUnion.mpr ⟨c A,mem_univ _,mem_filter.mpr ⟨ha,rfl⟩⟩
  calc
    _ ≤ _ := card_le_card sun
    _ ≤ ∑ a, (part a).card := card_biUnion_le
    _ ≤ ∑ _a : Fin n, M.card := sum_le_sum (fun a _ => hm.2.2 _ (filter_subset _ _) (hp a))
    _ = _ := by simp

end Sauer
