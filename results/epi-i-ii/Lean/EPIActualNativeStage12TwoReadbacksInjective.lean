import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarData
/-! Pure generic native iso-app injectivity, separate from the Coble
    geometry and any actual original frame conversion. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
namespace Stage12NativeReadback
/-- Native injectivity is the sole remaining calculation once the
    actual raw map and actual canonical map have the same signed
    generator on the same smaller open. No scheme-specific frame
    expression occurs in this proof. -/
theorem stage12_native_two_readbacks_injective
    (X : Scheme.{u}) (M N : X.Modules) (E : M ≅ N) (T : X.Opens)
    (c : Γ(X,T)) (x y : Γ(M,T)) (s : Γ(N,T))
    (hx : E.hom.app T x = c • s) (hy : E.hom.app T y = s) :
    x = c • y :=
  (ConcreteCategory.bijective_of_isIso (E.hom.app T)).injective
    (hx.trans (Stage11SignedNative.native_map_scalar_value E.hom T c hy).symm)

end Stage12NativeReadback
end EPIPaperISexticProj.E0AlgebraicSpecialization
