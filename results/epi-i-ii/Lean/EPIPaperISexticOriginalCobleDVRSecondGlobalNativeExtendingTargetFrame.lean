import EPIPaperISexticOriginalCobleDVRSecondGlobalNativeExceptionalGenerator
import EPIPaperISexticOriginalCobleDVRSecondNativeExtendingModules
import EPIActualIdealTimesModuleRegularFrame

/-! On each true original degree-one chart, use the literal power of
the true exceptional generator and the supplied ambient frame to
frame the same original extending target B. -/
noncomputable section
open AlgebraicGeometry CategoryTheory BiranII TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualIdealTimesRegularFrame EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalPrincipalOpen K v U t
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev M (d q : ℕ) := originalCobleDVRSecondExtendingAmbient K v d q
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q

theorem originalCobleDVRSecondGlobalNativeExtendingTarget_frame_from_generator
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U))
    (hD : IsDomain Γ(F K v,U.val)) (d q : ℕ)
    (e : O (V K v U t).val.toScheme ≅ (M K v d q).restrict (V K v U t).val.ι) :
    let V₀ := V K v U t
    let g := originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator K v U t q
    ∃ s : Γ(B K v d q,V₀.val),
      (originalCobleDVRSecondExtendingTargetInclusion K v d q).app V₀.val s =
        g • ambientCompatibleFrameSection (M K v d q) V₀.val e ∧
      ∃ e' : O V₀.val.toScheme ≅ (B K v d q).restrict V₀.val.ι,
        e'.hom = frameHom (B K v d q) V₀.val s := by
  let V₀ := V K v U t
  let g := originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator K v U t q
  let J := ((originalCobleDVRSecondGlobalExceptionalInclusion K v).ker)^q
  obtain ⟨hr,hJ⟩ := originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator_principal K v U t hD q
  obtain ⟨s,hs,hB⟩ := exists_actualIdealTimesModule_regular_frame J (M K v d q) V₀ g hr.left hJ e
  exact ⟨s,hs,frameIso (B K v d q) V₀.val s hB,frameIso_hom _ _ _ _⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
