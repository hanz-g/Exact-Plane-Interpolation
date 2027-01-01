import BiranIIGeneral

/-! The injective locus contains a nonempty principal open set. -/
namespace BiranII
open Module
noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι]

theorem distinct_open [CharZero K] : principalGood (fun p : ι → K × K => Function.Injective p) := by
  classical
  let S := Finset.univ.filter (fun j : ι × ι => j.1 ≠ j.2)
  let P : MvPolynomial (ι × Bool) K :=
    ∏ j ∈ S, (MvPolynomial.X (j.1,true) - MvPolynomial.X (j.2,true))
  have e (p : ι → K × K) :
      MvPolynomial.eval (components p) P ≠ 0 ↔ ∀ j ∈ S, (p j.1).1 ≠ (p j.2).1 := by
    simp only [P,map_prod,map_sub,MvPolynomial.eval_X,Finset.prod_ne_zero_iff,sub_ne_zero]
    rfl
  let a := Fintype.equivFin ι
  let r : ι → K × K := fun i => ((a i).val,0)
  refine ⟨P,⟨r,(e r).mpr ?_⟩,?_⟩
  · intro j hj he
    exact (Finset.mem_filter.mp hj).2 (a.injective (Fin.ext (Nat.cast_injective he)))
  · intro p hp i j he
    by_contra ne
    exact (e p).mp hp (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)
      (congrArg Prod.fst he)

theorem general_distinct [CharZero K] {R : (ι → K × K) → Prop} (h : principalGood R) :
    principalGood (fun q => Function.Injective q ∧ R q) := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  exact common_open distinct_open h

end
end BiranII
