import Combined
import Decomposition

set_option autoImplicit false
open Finset
namespace Sauer
variable {n : ℕ} {F M : Family (Fin n)}

theorem joint_cover (r : ℕ) (hr : 3 ≤ r) (hn : 2*n ≤ 4 + r*(r-1))
    (hf : Uniform (r+1) F) (hm : MaximalSize F M) : Desired F M r := by
  by_cases h : n = 0
  · have he : F = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A ha
      have h' := card_le_univ A
      rw [hf _ ha,Fintype.card_fin] at h'
      omega
    subst F
    exact ⟨∅,by simp [Uniform],by simp [Covers],by simp⟩
  let : NeZero n := ⟨h⟩
  apply Joint.combine r hr hm hf
  calc
    2 * F.card ≤ 2 * (n * M.card) := Nat.mul_le_mul_left _ (residue_bound hf hm)
    _ = 2*n*M.card := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hn
/-- Problem 719 in a quadratic range. -/
theorem erdos_719_joint :
    ∀ r : ℕ, 3 ≤ r → ∀ n : ℕ, 2*n ≤ 4 + r*(r-1) →
    ∀ H : Finset (Finset (Fin n)),
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn H h
  exact erdos_719_of_cover h (fun _ _ hf hm => joint_cover r hr hn hf hm)
end Sauer
