import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarData

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
namespace Stage11SignedNative
/-! Obtain the value of a three-iso composition once on abstract
native modules; do not normalize the concrete W sheaf isomorphisms
while elaborating a congruence motive. -/
private theorem three_native_iso_application
    {X : Scheme.{u}} {M₀ M₁ M₂ M₃ : X.Modules}
    (e : M₀ ≅ M₃) (a : M₀ ≅ M₁) (b : M₁ ≅ M₂) (c : M₂ ≅ M₃)
    (h : e = a ≪≫ b ≪≫ c) (T : X.Opens) (s : Γ(M₀,T)) :
    e.hom.app T s = c.hom.app T (b.hom.app T (a.hom.app T s)) := by
  subst e
  rfl

set_option maxHeartbeats 1000000 in
theorem actual_stage11_signed_ambient_iso_application
    (d q : ℕ) (T : (W K).Opens) (s : Γ(S K d q,T)) :
    (originalCobleDVRSecondWNativeAmbientSignedIso K (v K) d q).hom.app T s =
      (originalCobleActualWAmbientDegreeCastIso K d q).hom.app T ((rawIso K d q).hom.app T ((fromGamma K d q).hom.app T s)) :=
  three_native_iso_application (X := W K)
    (M₀ := S K d q) (M₁ := G K d q) (M₂ := Z K d q) (M₃ := Z' K d q)
    (originalCobleDVRSecondWNativeAmbientSignedIso K (v K) d q)
    (fromGamma K d q) (rawIso K d q) (originalCobleActualWAmbientDegreeCastIso K d q)
    (original_Coble_actual_W_signed_ambient_iso_split K d q) T s
end Stage11SignedNative
end EPIPaperISexticProj.E0AlgebraicSpecialization
