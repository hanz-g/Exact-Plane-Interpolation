import BiranIIOriginalFirstMappedQuotientRegular

namespace BiranII.OriginalFirstPrincipalMappedQuotientRegular
open AlgebraicGeometry
open BiranII.OriginalFirstMappedQuotientRegular
set_option autoImplicit false
noncomputable section
universe u

theorem regular_image_mod_image_span
    {P H : Type u} [CommRing P] [CommRing H] (η : P →+* H)
    (hη : Etale (Spec.map (CommRingCat.ofHom η))) (a b : P)
    (hreg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({a} : Set P)) b)) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({η a} : Set H)) (η b)) := by
  let A : Ideal P := Ideal.span ({a} : Set P)
  let B : Ideal H := Ideal.span ({η a} : Set H)
  let Regular (D : Ideal H) : Prop := IsLeftRegular (Ideal.Quotient.mk D (η b))
  have hMap : A.map η = B := by
    change (Ideal.span ({a} : Set P)).map η = Ideal.span ({η a} : Set H)
    rw [Ideal.map_span, Set.image_singleton]
  have hMapped : Regular (A.map η) := regular_in_mapped_quotient η hη A b hreg
  have hB : Regular B := Eq.mp (congrArg Regular hMap) hMapped
  exact hB

end
end BiranII.OriginalFirstPrincipalMappedQuotientRegular
