import Extra
/- Exact types and trusted axioms. The last two examples check the endpoints. -/
set_option autoImplicit false
#check Sauer.Joint.combine
#print axioms Sauer.Joint.combine
#check Sauer.joint_cover
#print axioms Sauer.joint_cover
#check Sauer.erdos_719_joint
#print axioms Sauer.erdos_719_joint
#check Sauer.Fourteen.correct
#print axioms Sauer.Fourteen.correct
#check Sauer.code_bound
#print axioms Sauer.code_bound
#check Sauer.Fourteen.pure
#print axioms Sauer.Fourteen.pure
#check Sauer.erdos_719_five
#print axioms Sauer.erdos_719_five

example (H : Finset (Finset (Fin 192))) (h : H.IsUniform 20) :
    ∃ D : Finset (Finset (Fin 192)),
      H.IsCompleteHypergraphDecomposition 20 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 192 20 21 :=
   Sauer.erdos_719_joint 20 (by decide) 192 (by decide) H h

example (H : Finset (Finset (Fin 14))) (h : H.IsUniform 5) :
    ∃ D : Finset (Finset (Fin 14)),
      H.IsCompleteHypergraphDecomposition 5 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 14 5 6 :=
   Sauer.erdos_719_five 14 (by decide) H h
