import Joint
import Allocate

/- One graph, one greedy set and two realisations as a cover. -/
set_option autoImplicit false
open Finset
namespace Sauer.Joint
variable {α : Type*} [DecidableEq α] {F M : Family α} {U T : Finset α}
    {k : ℕ} {W : Finset α → Finset α} {f : Finset α → α → α}

theorem budget {k m D z e w g i b j : ℕ} (hk : 3 ≤ k)
    (hw : w + D = k*m + z) (he : e + b + 2*m + D ≤ g + 2*z)
    (hg : 2*g ≤ (4 + k*(k-1))*m) (hi : i < m) (hj : D + j < 3*m)
    (hp : (2*k-1)*w ≤ 2*e + 2*b + (k-3)*(k-3)*i + (2*k-3)*j) : False := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2*(3+a)-1 = 5+2*a by omega,show 3+a-3=a by omega,
      show 2*(3+a)-3 = 3+2*a by omega] at hp
  rw [show 3+a-1 = 2+a by omega] at hg
  have I := Nat.mul_le_mul_left (a*a) (le_of_lt hi)
  have J := Nat.mul_lt_mul_of_pos_left hj (show 0 < 3+2*a by omega)
  have W' := congrArg (fun t => (5+2*a)*t) hw
  nlinarith only [I,J,hp,hg,he,W',Nat.zero_le (a*z), Nat.zero_le z]

variable {β : Type*} [DecidableEq β]

def charge (B : Finset (β × β)) (x : β) := (B.filter fun p => p.1 = x).card
def charged (B : Finset (β × β)) (P : Finset β) := (B.filter fun p => p.1 ∈ P).image Prod.snd
theorem debt (B : Finset (β × β)) (P : Finset β) :
    (charged B P).card ≤ (∑ x ∈ P, charge B x) ∧ (∑ x ∈ P, charge B x) ≤ B.card := by
  unfold charged charge
  rw [sum_card_fiberwise_eq_card_filter B P Prod.fst]
  exact ⟨card_image_le,card_filter_le _ _⟩

theorem select_charge (B : Finset (β × β)) (P : Finset β) :
    ∃ Q ⊆ P, (∑ v ∈ P, (3-charge B v)) + (charged B Q).card ≤ 3 * Q.card := by
  let Q := P.filter fun v => charge B v ≤ 3
  have eq : ∑ v ∈ P, (3-charge B v) = ∑ v ∈ Q, (3-charge B v) := by
    refine (sum_subset (show Q ⊆ P from filter_subset _ _) ?_).symm
    intro x h hn
    have hu : ¬ charge B x ≤ 3 := fun e => hn (mem_filter.mpr ⟨h,e⟩)
    omega
  refine ⟨Q, filter_subset _ _,?_⟩
  rw [eq]
  calc
    _ ≤ (∑ v ∈ Q, (3-charge B v)) + ∑ v ∈ Q, charge B v :=
      Nat.add_le_add_left (debt B Q).1 _
    _ = ∑ v ∈ Q, (3:ℕ) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v hv => Nat.sub_add_cancel (mem_filter.mp hv).2
    _ = _ := by simp [Nat.mul_comm]

def slice (P : Finset (Ticket α)) (U : Finset α) :=
  P.filter (fun t => t.1 = U) |>.image Prod.snd
theorem in_slice {P : Finset (Ticket α)} {x : α} : x ∈ slice P U ↔ (U,x) ∈ P := by
  constructor
  · intro h
    obtain ⟨⟨V,y⟩,ht,hxy⟩ := mem_image.mp h
    obtain ⟨hp,he⟩ := mem_filter.mp ht
    cases (show V=U from he)
    cases (show y=x from hxy)
    exact hp
  · intro h
    exact mem_image.mpr ⟨(U,x), mem_filter.mpr ⟨h,rfl⟩, rfl⟩

theorem slice_lower {P : Finset (Ticket α)} (hn : P ⊆ bundle M W) :
    P.card ≤ ∑ U ∈ M, (slice P U).card := by
  rw [← size_bundle]
  apply card_le_card
  rintro ⟨U,x⟩ h
  exact mem_bundle.mpr ⟨(mem_bundle.mp (hn h)).1,in_slice.mpr h⟩

theorem slice_upper (P : Finset (Ticket α)) :
    ∑ U ∈ M, (slice P U).card ≤ P.card := by
  rw [← size_bundle]
  apply card_le_card
  rintro ⟨U,x⟩ h
  exact in_slice.mp (mem_bundle.mp h).2
end Sauer.Joint
