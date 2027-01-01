import BiranIISurjectiveKernelSquare
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Flat.Basic

namespace BiranII.OriginalFirstMappedQuotientRegular
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.SurjectiveKernelSquare
set_option autoImplicit false
noncomputable section
universe u

theorem regular_in_mapped_quotient
    {P H : Type u} [CommRing P] [CommRing H] (η : P →+* H)
    (hη : Etale (Spec.map (CommRingCat.ofHom η))) (A : Ideal P) (b : P)
    (hreg : IsLeftRegular (Ideal.Quotient.mk A b)) :
    IsLeftRegular (Ideal.Quotient.mk (A.map η) (η b)) := by
  let B := A.map η
  let i : P →+* P ⧸ A := Ideal.Quotient.mk A
  let j : H →+* H ⧸ B := Ideal.Quotient.mk B
  let leB : A ≤ B.comap η := Ideal.le_comap_map
  let f : P ⧸ A →+* H ⧸ B := Ideal.quotientMap B η leB
  have hc : j.comp η = f.comp i := (Ideal.quotientMap_comp_mk leB).symm
  have hk : (RingHom.ker i).map η = RingHom.ker j := by
    change (RingHom.ker (Ideal.Quotient.mk A)).map η = RingHom.ker (Ideal.Quotient.mk B)
    rw [Ideal.mk_ker, Ideal.mk_ker]
  have hP : IsPushout (CommRingCat.ofHom η) (CommRingCat.ofHom i)
      (CommRingCat.ofHom j) (CommRingCat.ofHom f) :=
    isPushout_of_surjective_ker_map η i j f
      Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective hc hk
  have hC := isPullback_SpecMap_of_isPushout _ _ _ _ hP
  have hEf : Etale (Spec.map (CommRingCat.ofHom f)) :=
    MorphismProperty.of_isPullback (P := @Etale) hC hη
  have hF : f.Flat := Flat.SpecMap_iff.mp (Etale.iff_flat_and_formallyUnramified.mp hEf).1
  let _ : Algebra (P ⧸ A) (H ⧸ B) := f.toAlgebra
  let _ : Module.Flat (P ⧸ A) (H ⧸ B) := RingHom.flat_algebraMap_iff.mp hF
  have hS : IsSMulRegular (P ⧸ A) (i b) := isLeftRegular_iff.mp hreg
  have hT : IsLeftRegular (f (i b)) :=
    (hS.of_flat (S := H ⧸ B)).isLeftRegular
  exact (show f (i b) = Ideal.Quotient.mk B (η b) from Ideal.quotientMap_mk) ▸ hT

end
end BiranII.OriginalFirstMappedQuotientRegular
