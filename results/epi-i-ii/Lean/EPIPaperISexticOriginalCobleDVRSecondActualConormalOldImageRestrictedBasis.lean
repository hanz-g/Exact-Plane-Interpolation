import EPIPaperISexticOriginalCobleDVRSecondActualConormalOldImageRowBasis
import EPIPaperISexticOriginalCobleDVRSecondActualNativeConormalClassRestriction

/-! The actual selected old-conormal image basis persists on every
smaller real first-family affine. Restrict the true ideal element and
the original regular pair, carry the unit through the actual centre
quotient map, and then apply the already verified original old image
basis. This does not assume an abstract trivialization of the old line. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K v
private abbrev I := originalCobleDVRSecondCenter K v
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K v)).obj (I K v).sheaf
private abbrev R (U : (Y K v).affineOpens) := Γ(Y K v,U.val)
private abbrev J (U : (Y K v).affineOpens) := (I K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev W (U : (Y K v).affineOpens) := (c K v)⁻¹ᵁ U.val
private abbrev q (U : (Y K v).affineOpens) := Ideal.Quotient.mk (J K v U)
private abbrev z := originalCobleDVRSecondActualNativeConormalClass K v
private abbrev p := originalCobleDVRSecondConormalGlobalOldMap K v
variable (r : OriginalCobleDVRSecondCentralPairIndex K v)
variable (V : (Y K v).affineOpens) (h : V≤r.U)
private abbrev j : W K v V ⟶ W K v r.U :=
  (Opens.map (c K v).base).map (homOfLE (show V.val≤r.U.val from h))

theorem original_Coble_DVR_second_actual_old_conormal_restricted_unit_row_basis
    (x : Y K v) (hx : x∈V.val)
    (X : J K v r.U) (l m : R K v r.U) (u : (D K v r.U)ˣ)
    (hX : X.val=l*r.tτ.val+m*r.tg.val)
    (hu : q K v r.U m=(u:D K v r.U)) :
    Function.Bijective (fun a : Γ(G K,W K v V) =>
      a • (p K v).app (W K v V) ((M K v).presheaf.map (j K v r V h).op (z K v r.U X))) := by
  let s := originalCobleDVRSecondActualConormalRestrictedPair K v r V h x hx
  let ϕ : R K v r.U →+* R K v V := (originalCobleDVRSecondAffineRestriction K v h).hom
  let ψ : D K v r.U →+* D K v V := originalCobleDVRSecondNativeCentreRestriction K v h
  let X' : J K v V := originalCobleDVRSecondActualConormalRestrictedIdealElement K v h X
  let u' : (D K v V)ˣ := Units.map ψ.toMonoidHom u
  have hY : X'.val=ϕ l*(show R K v V from s.tτ.val)+ϕ m*(show R K v V from s.tg.val) := by
    change ϕ X.val=ϕ l*ϕ r.tτ.val+ϕ m*ϕ r.tg.val
    exact (congrArg ϕ hX).trans ((map_add ϕ _ _).trans
      (congrArg₂ (·+·) (map_mul ϕ _ _) (map_mul ϕ _ _)))
  have hRead : q K v V (ϕ m)=(u':D K v V) := congrArg ψ hu
  have hBasis := original_Coble_DVR_second_actual_old_conormal_image_unit_row_basis
    K v s X' (ϕ l) (ϕ m) u' hY hRead
  have hRes : (M K v).presheaf.map (j K v r V h).op (z K v r.U X) = z K v V X' :=
    original_Coble_DVR_second_actual_native_conormal_class_restrict K v h X
  have hEq : (fun a : Γ(G K,W K v V) =>
      a • (p K v).app (W K v V) ((M K v).presheaf.map (j K v r V h).op (z K v r.U X))) =
      (fun a : Γ(G K,W K v V) => a • (p K v).app (W K v V) (z K v V X')) := by
    funext a
    exact congrArg (fun z₀ : Γ(M K v,W K v V) => a • (p K v).app (W K v V) z₀) hRes
  exact (congrArg Function.Bijective hEq).mpr hBasis

end EPIPaperISexticProj.E0AlgebraicSpecialization
