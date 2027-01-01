import BiranIINativeIsoRestrictionTop

/-! Transport the fixed original outer trace into the very same
canonical projective line target via the actual seam isomorphism.
This is a value-level comparison of the two native section maps;
the new chosen module iso is forced by the actual old one. -/
namespace BiranII.NativeFixedAttachingTraceTransport
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativePullbackSections
open BiranII.NativeIsoRestrictionTop BiranII.NativePullbackTopUnitNaturality
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X X₀ R R₀ P : Scheme.{u}}

def nativeFixedAttachingTraceIso
    (eX : X ≅ X₀) (eR : R ≅ R₀) (j : R ⟶ X) (j₀ : R₀ ⟶ X₀)
    (h : j ≫ eX.hom = eR.hom ≫ j₀)
    {M : X.Modules} {M₀ : X₀.Modules} (eM : M ≅ (pullback eX.hom).obj M₀)
    (w₀ : R₀ ≅ P) (T : P.Modules)
    (e₀ : (pullback j₀).obj M₀ ≅ (pullback w₀.hom).obj T) :
    (pullback j).obj M ≅ (pullback (eR ≪≫ w₀).hom).obj T :=
  nativeIsoRestrictionModuleCompare eX eR j j₀ h eM ≪≫
    (pullback eR.hom).mapIso e₀ ≪≫ (pullbackComp eR.hom w₀.hom).app T

theorem actual_native_fixed_attaching_trace_transport
    (eX : X ≅ X₀) (eR : R ≅ R₀) (j : R ⟶ X) (j₀ : R₀ ⟶ X₀)
    (h : j ≫ eX.hom = eR.hom ≫ j₀)
    {M : X.Modules} {M₀ : X₀.Modules} (eM : M ≅ (pullback eX.hom).obj M₀)
    (w₀ : R₀ ≅ P) (T : P.Modules)
    (e₀ : (pullback j₀).obj M₀ ≅ (pullback w₀.hom).obj T)
    (s : Γ(M₀,⊤)) (t : Γ(T,⊤))
    (ht : e₀.hom.app ⊤ (actualNativePullSection j₀ M₀ ⊤ s) =
      actualNativePullSection w₀.hom T ⊤ t) :
    (nativeFixedAttachingTraceIso eX eR j j₀ h eM w₀ T e₀).hom.app ⊤
      (actualNativePullSection j M ⊤
        (eM.inv.app ⊤ (actualNativePullSection eX.hom M₀ ⊤ s))) =
      actualNativePullSection (eR ≪≫ w₀).hom T ⊤ t := by
  let A := (pullback j₀).obj M₀
  let B := (pullback w₀.hom).obj T
  let v : Γ(A,⊤) := actualNativePullSection j₀ M₀ ⊤ s
  let z : Γ(B,⊤) := actualNativePullSection w₀.hom T ⊤ t
  let e₁ := nativeIsoRestrictionModuleCompare eX eR j j₀ h eM
  let e₂ := (pullback eR.hom).mapIso e₀
  let e₃ := (pullbackComp eR.hom w₀.hom).app T
  have h₁ : e₁.hom.app ⊤ (actualNativePullSection j M ⊤
        (eM.inv.app ⊤ (actualNativePullSection eX.hom M₀ ⊤ s))) =
      actualNativePullSection eR.hom A ⊤ v :=
    actual_native_iso_restriction_top_compare eX eR j j₀ h eM s
  have h₂ : e₂.hom.app ⊤ (actualNativePullSection eR.hom A ⊤ v) =
      actualNativePullSection eR.hom B ⊤ z := by
    exact (actual_native_pullback_top_unit_naturality eR.hom e₀.hom v).trans
      (congrArg (actualNativePullSection eR.hom B ⊤) ht)
  have h₃ : e₃.hom.app ⊤ (actualNativePullSection eR.hom B ⊤ z) =
      actualNativePullSection (eR ≪≫ w₀).hom T ⊤ t :=
    actual_native_pullback_top_unit_comp w₀.hom eR.hom T t
  change e₃.hom.app ⊤ (e₂.hom.app ⊤ (e₁.hom.app ⊤
    (actualNativePullSection j M ⊤ (eM.inv.app ⊤ (actualNativePullSection eX.hom M₀ ⊤ s))))) = _
  rw [h₁,h₂,h₃]

end
end BiranII.NativeFixedAttachingTraceTransport
