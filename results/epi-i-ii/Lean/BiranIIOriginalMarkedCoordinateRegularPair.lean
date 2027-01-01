import BiranIINativeFlatRegularPair
import BiranIIOriginalFirstDistinctCoordinateRegular
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The original centered surface coefficient chart sends the two
polynomial variables to the genuine regular pair generating the same
mark ideal kerρ. No coordinate choice or base replacement. -/
namespace BiranII.OriginalMarkedCoordinateRegularPair
open AlgebraicGeometry CategoryTheory
open BiranII.NativeFlatRegularPair BiranII.OriginalFirstDistinctCoordinateRegular
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u
theorem actual_original_marked_coordinate_regular_pair
    {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (ρ : A →ₐ[k] k)
    (hKer : RingHom.ker ρ.toRingHom =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))) :
    let J : Ideal A := RingHom.ker ρ.toRingHom
    let a := coord (MvPolynomial.X (0 : Fin 2))
    let b := coord (MvPolynomial.X (1 : Fin 2))
    a ∈ J ∧ b ∈ J ∧ Ideal.span ({a,b} : Set A) = J ∧
    a ∈ A⁰ ∧ b ∈ A⁰ ∧
    Ideal.Quotient.mk (Ideal.span ({a} : Set A)) b ∈
      (A ⧸ Ideal.span ({a} : Set A))⁰ := by
  intro J a b
  let P := MvPolynomial (Fin 2) k
  let x : P := MvPolynomial.X 0
  let y : P := MvPolynomial.X 1
  let f : P →+* A := coord.toRingHom
  have hf : f.Flat := Flat.SpecMap_iff.mp (Etale.iff_flat_and_formallyUnramified.mp hEtale).1
  let _ : Algebra P A := f.toAlgebra
  let _ : Module.Flat P A := RingHom.flat_algebraMap_iff.mp hf
  have hx : x ∈ P⁰ := mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero (R := k) (0 : Fin 2))
  have hy : y ∈ P⁰ := mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero (R := k) (1 : Fin 2))
  have hd : (0 : Fin 2) ≠ 1 := by decide
  have hq : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({x} : Set P)) y) :=
    distinct_variable_regular_in_quotient (k := k) hd
  have hq' : Ideal.Quotient.mk (Ideal.span ({x} : Set P)) y ∈
      (P ⧸ Ideal.span ({x} : Set P))⁰ :=
    isRegular_iff_mem_nonZeroDivisors.mp
      ⟨hq,fun r s hrs => hq (by simpa only [mul_comm] using hrs)⟩
  obtain ⟨ha0,hb0,hbar⟩ := actual_native_flat_mapped_regular_pair (B := A) x y hx hy hq'
  have hSet : Set.range (fun j : Fin 2 => coord (MvPolynomial.X j)) = ({a,b} : Set A) := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp [a,b]
    · intro hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with hz | hz
      · exact ⟨0,hz.symm⟩
      · exact ⟨1,hz.symm⟩
  have hJ : Ideal.span ({a,b} : Set A) = J :=
    (congrArg Ideal.span hSet).symm.trans hKer.symm
  exact ⟨hJ ▸ Ideal.subset_span (by simp),hJ ▸ Ideal.subset_span (by simp),hJ,ha0,hb0,hbar⟩

end
end BiranII.OriginalMarkedCoordinateRegularPair
