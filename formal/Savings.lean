import Swap
import Tickets
import Mathlib.Tactic.Choose

/- Common definitions for both covering strategies. -/
set_option autoImplicit false
open Finset
namespace Sauer
variable {α : Type*} [DecidableEq α] {F M : Family α} {U T : Finset α}
    {k : ℕ} {W : Finset α → Finset α} {f : Finset α → α → α}

def Plans (F M : Family α) (k : ℕ) (W : Finset α → Finset α)
    (f : Finset α → α → α) :=
  ∀ U ∈ M, Policy F M k U U (marks M F U) (W U) (f U)

theorem plans_exists (hm : MaximalSize F M) (hf : Uniform (k+1) F) [Nonempty α] :
    ∃ W f, Plans F M k W f := by
  classical
  have hh : ∀ U ∈ M, ∃ V g, Policy F M k U U (marks M F U) V g := by
    intro U hU
    have e : U ∩ marks M F U = marks M F U :=
      inter_eq_right.mpr mark_sub
    simpa only [e] using policies hm hf hU U Subset.rfl
  choose! W f hp using hh
  exact ⟨W,f,hp⟩

noncomputable def overlap (F M : Family α) : Family α := by
  classical
  exact (F \ M).filter fun T => ∀ U ∈ M, ¬Private M F U T

theorem mem_overlap : T ∈ overlap F M ↔
    T ∈ F ∧ T ∉ M ∧ ∀ U ∈ M, ¬Private M F U T := by
  classical
  simp only [overlap,mem_filter,mem_sdiff,and_assoc]

def Desired (F M : Family α) (k : ℕ) :=
  ∃ C : Family α, Uniform k C ∧ Covers F C ∧ C.card ≤ k * M.card

def fee (A : Finset α) := (A.card+1)/2
end Sauer
