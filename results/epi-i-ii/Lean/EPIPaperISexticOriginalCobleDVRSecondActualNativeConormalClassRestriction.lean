import EPIPaperISexticOriginalCobleDVRSecondActualNativeConormalClass

/-! Restrict the genuine included original ideal element before taking
its pulled conormal class. Native restriction is the same sheaf
map on the actual Gamma inverse-image open. This is the literal bridge
for equalities of Euler rows modulo the same ideal square on common
physical first-family affines. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K v
private abbrev I := originalCobleDVRSecondCenter K v
private abbrev R (U : (F K v).affineOpens) := Γ(F K v,U.val)
private abbrev J (U : (F K v).affineOpens) := (I K v).ideal U
private abbrev W (U : (F K v).affineOpens) := (c K v) ⁻¹ᵁ U.val
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K v)).obj (I K v).sheaf
private abbrev s := originalCobleDVRSecondActualConormalIncludedSection K v
private abbrev z := originalCobleDVRSecondActualNativeConormalClass K v
variable {U V : (F K v).affineOpens}

def originalCobleDVRSecondActualConormalRestrictedIdealElement
    (h : V≤U) (x : J K v U) : J K v V :=
  ⟨(originalCobleDVRSecondAffineRestriction K v h).hom x.val,
    (congrArg (fun L : Ideal (R K v V) =>
      (originalCobleDVRSecondAffineRestriction K v h).hom x.val ∈ L)
      (originalCobleDVRSecondCentre_restriction_eq K v h)).mp
        (Ideal.mem_map_of_mem _ x.property)⟩

private abbrev xres (h : V≤U) :=
  originalCobleDVRSecondActualConormalRestrictedIdealElement K v h

private abbrev j (h : V≤U) : V.val ⟶ U.val :=
  homOfLE (show V.val≤U.val from h)

private theorem included_restrict (h : V≤U) (x : J K v U) :
    (I K v).sheaf.presheaf.map (j K v h).op (s K v U x) =
      s K v V (xres K v h x) := by
  apply (I K v).sheafι_app_injective V.val
  let ρ : R K v U →+* R K v V := (originalCobleDVRSecondAffineRestriction K v h).hom
  have h₁ : (I K v).sheafι.app V.val
      ((I K v).sheaf.presheaf.map (j K v h).op (s K v U x)) =
      ρ ((I K v).sheafι.app U.val (s K v U x)) :=
    (I K v).sheafι_app_map (j K v h) (s K v U x)
  have h₂ : (I K v).sheafι.app U.val (s K v U x)=x.val :=
    (I K v).sheafι_app_sectionMk _ _
  have h₃ : (I K v).sheafι.app V.val (s K v V (xres K v h x))=ρ x.val :=
    (I K v).sheafι_app_sectionMk _ _
  exact h₁.trans ((congrArg ρ h₂).trans h₃.symm)

theorem original_Coble_DVR_second_actual_native_conormal_class_restrict
    (h : V≤U) (x : J K v U) :
    (M K v).presheaf.map ((Opens.map (c K v).base).map (j K v h)).op
      (z K v U x) = z K v V (xres K v h x) := by
  let pull : Γ((I K v).sheaf,V.val) → Γ(M K v,W K v V) :=
    actualNativePullSection (c K v) (I K v).sheaf V.val
  have h₁ := actualNativePullSection_restrict (c K v) (I K v).sheaf
    (j K v h) (s K v U x)
  exact h₁.symm.trans (congrArg pull (included_restrict K v h x))

/-- Exact native comparison on one genuine common smaller pair open.
No equality of abstractly chosen local frames is assumed. -/
theorem original_Coble_DVR_second_actual_native_conormal_classes_agree_on_common_pair
    {U₀ U₁ : (F K v).affineOpens}
    (r : OriginalCobleDVRSecondCentralPairIndex K v)
    (h₀ : r.U≤U₀) (h₁ : r.U≤U₁) (x₀ : J K v U₀) (x₁ : J K v U₁) :
    ((M K v).presheaf.map ((Opens.map (c K v).base).map (j K v h₀)).op
      (z K v U₀ x₀) =
     (M K v).presheaf.map ((Opens.map (c K v).base).map (j K v h₁)).op
      (z K v U₁ x₁)) ↔
    ((originalCobleDVRSecondAffineRestriction K v h₀).hom x₀.val -
     (originalCobleDVRSecondAffineRestriction K v h₁).hom x₁.val)∈(J K v r.U)^2 := by
  have hA := original_Coble_DVR_second_actual_native_conormal_class_restrict K v h₀ x₀
  have hB := original_Coble_DVR_second_actual_native_conormal_class_restrict K v h₁ x₁
  have h := original_Coble_DVR_second_actual_native_conormal_class_eq K v r
    (xres K v h₀ x₀) (xres K v h₁ x₁)
  constructor
  · intro H
    exact h.mp (hA.symm.trans (H.trans hB))
  · intro H
    exact hA.trans ((h.mpr H).trans hB.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
