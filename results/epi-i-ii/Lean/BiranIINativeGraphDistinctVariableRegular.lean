import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Distinct origin variables form a regular pair even over the
actual parameter quotient ring, which need not itself be a field. -/
namespace BiranII.NativeGraphDistinctVariableRegular
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_distinct_variable_quotient_regular
    {R : Type u} {ι : Type w} [CommRing R] {i j : ι} (hij : i ≠ j) :
    let I := Ideal.span ({MvPolynomial.X i} : Set (MvPolynomial ι R))
    IsLeftRegular (Ideal.Quotient.mk I (MvPolynomial.X j)) := by
  classical
  intro I p q hpq
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective q
  apply Ideal.Quotient.eq.mpr
  have hKill : MvPolynomial.X j * (p - q) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul,map_sub, mul_sub, sub_eq_zero]
    exact hpq
  let S : Set ι := {i}
  have hSpan : Ideal.span (MvPolynomial.X '' S : Set (MvPolynomial ι R)) = I := by
    rw [show S = ({i} : Set ι) from rfl, Set.image_singleton]
  have hSupp := MvPolynomial.mem_ideal_span_X_image.mp (show
    MvPolynomial.X j * (p - q) ∈ Ideal.span (MvPolynomial.X '' S) by rw [hSpan]; exact hKill)
  rw [← hSpan]
  apply MvPolynomial.mem_ideal_span_X_image.mpr
  intro m hm
  let v := Finsupp.single j 1 + m
  have hv : v ∈ (MvPolynomial.X j * (p - q)).support := by
    rw [MvPolynomial.support_X_mul]
    exact Finset.mem_map.mpr ⟨m,hm,rfl⟩
  obtain ⟨k,hk,hvk⟩ := hSupp v hv
  have hki : k = i := hk
  subst k
  refine ⟨i,Set.mem_singleton _,?_⟩
  simpa only [v, Finsupp.add_apply, Finsupp.single_eq_of_ne hij, zero_add] using hvk

end
end BiranII.NativeGraphDistinctVariableRegular
