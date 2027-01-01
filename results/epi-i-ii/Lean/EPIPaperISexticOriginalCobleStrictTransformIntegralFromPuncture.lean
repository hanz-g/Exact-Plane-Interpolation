import EPIPaperISexticOriginalCobleActualStrictTransformBirational
import Mathlib.AlgebraicGeometry.Properties

/-! Integral schematic image of the true original punctured curve.
This establishes the precise Γ integrality needed by W without
opening the independent normalization-replay closure. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace EPI.ActualIntegralSchematicImage
universe u

theorem integral_image {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [QuasiCompact f] :
    IsIntegral f.image := by
  let C := f.ker.subschemeCover.openCover
  let _ : ∀ U : C.I₀, IsReduced (C.X U) := by
    intro U
    let R := Γ(Y,U.val) ⧸ f.ker.ideal U
    let e := f.ker.subschemeObjIso U
    let a := f.toImage.app (f.imageι ⁻¹ᵁ U.val)
    let _ : _root_.IsReduced Γ(f.image, f.imageι ⁻¹ᵁ U.val) :=
      isReduced_of_injective a.hom (f.toImage_app_injective U)
    let _ : _root_.IsReduced R :=
      isReduced_of_injective e.inv.hom e.symm.commRingCatIsoToRingEquiv.injective
    exact inferInstanceAs (IsReduced (Spec (CommRingCat.of R)))
  let _ : IsReduced f.image := IsReduced.of_openCover f.image C
  have h₁ : IsIrreducible (Set.range f.toImage) := by
    simpa only [Set.image_univ] using (IrreducibleSpace.isIrreducible_univ X).image
      (fun z : X => f.toImage z) f.toImage.continuous.continuousOn
  have h₂ : IsIrreducible (Set.univ : Set f.image) :=
    f.toImage.denseRange.closure_eq ▸ h₁.closure
  let _ : IrreducibleSpace f.image :=
    { isPreirreducible_univ := h₂.isPreirreducible
      toNonempty := Nonempty.map f.toImage inferInstance }
  exact isIntegral_of_irreducibleSpace_of_isReduced f.image

end EPI.ActualIntegralSchematicImage

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleActualStrictTransform_isIntegral_fromPuncture :
    IsIntegral (OriginalCobleActualStrictTransform K) := by
  let q := originalCoblePuncturedSexticToCurve K
  let f := originalCoblePuncturedSexticToOld K
  let _ : IsOpenImmersion q := originalCoblePuncturedSexticToCurve_isOpenImmersion K
  let x := genericPoint (LiteralSexticQuotientProj K)
  have hx : x ∈ q.opensRange :=
    (originalCoblePuncturedSexticToCurve_opensRange K).ge
      (originalCobleCurvePuncturedOpen_contains_generic K)
  obtain ⟨z,_⟩ := Scheme.Hom.mem_opensRange.mp hx
  let _ : Nonempty (OriginalCoblePuncturedSextic K) := ⟨z⟩
  let _ : IsIntegral (OriginalCoblePuncturedSextic K) := isIntegral_of_isOpenImmersion q
  let _ : QuasiCompact f := originalCoblePuncturedSexticToOld_quasiCompact K
  exact EPI.ActualIntegralSchematicImage.integral_image f

end EPIPaperISexticProj.E0AlgebraicSpecialization
