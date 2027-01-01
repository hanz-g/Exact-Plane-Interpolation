import EPIActualNativeSquareRestrictedFrameScalar
/-! A literal full inverse-image native frame in the existing actual
scheme square. The identity restriction is computed generically,
before elaborating any large original Coble module. -/
noncomputable section
namespace EPI.ActualNativeRegularProductPullback
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
theorem actual_native_square_full_pullback_frame_value_of_scalar
    {X Y Z D : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (a : Z ⟶ D) (b : D ⟶ X)
    (h : g≫f=a≫b) (M : X.Modules) (N : D.Modules)
    (e : (pullback b).obj M ≅ N)
    (E : (pullback g).obj ((pullback f).obj M) ≅ (pullback a).obj N)
    (hE : E=actualNativeTopSquareModuleIso f g a b h M N e)
    (U : X.Opens) (V : Y.Opens) (T : D.Opens)
    (hV : V≤f⁻¹ᵁ U) (hT : T≤b⁻¹ᵁ U) (hA : g⁻¹ᵁ V≤a⁻¹ᵁ T)
    (s : O U.toScheme ≅ M.restrict U.ι)
    (t : O T.toScheme ≅ N.restrict T.ι) (r : Γ(D,T))
    (hs : e.hom.app T
      (ambientCompatibleFrameSection ((pullback b).obj M) T
        (restrictedPulledProductFrame b M U T hT s)) = r • ambientCompatibleFrameSection N T t) :
    let R := g⁻¹ᵁ V
    let P := (pullback f).obj M
    let s₁ := restrictedPulledProductFrame f M U V hV s
    let s₂ := pullbackOpenFrame g V P s₁
    let t₂ := restrictedPulledProductFrame a N T R hA t
    E.hom.app R (ambientCompatibleFrameSection ((pullback g).obj P) R s₂) =
      a.appLE T R hA r • ambientCompatibleFrameSection ((pullback a).obj N) R t₂ := by
  let R := g⁻¹ᵁ V
  let P := (pullback f).obj M
  let Q := (pullback g).obj P
  let s₁ := restrictedPulledProductFrame f M U V hV s
  let s₂ := pullbackOpenFrame g V P s₁
  let x : Γ(Q,R) := ambientCompatibleFrameSection Q R s₂
  have hi : homOfLE (le_rfl : R≤R) = 𝟙 R := Subsingleton.elim _ _
  have hRes : Q.presheaf.map (homOfLE (le_rfl : R≤R)).op x = x := by
    rw [hi,op_id]
    exact ConcreteCategory.congr_hom (Q.presheaf.map_id (op R)) x
  have hId : ambientCompatibleFrameSection Q R
      (restrictedPulledProductFrame g P V R le_rfl s₁) =
        ambientCompatibleFrameSection Q R s₂ :=
    (actual_over_site_frame_section_restrict Q (T := R) (U := R) le_rfl s₂).trans hRes
  have hVal := actual_native_square_restricted_frame_value_of_scalar f g a b h M N e E hE
    U V T R hV hT le_rfl hA s t r hs
  exact (congrArg (E.hom.app R).hom hId.symm).trans hVal

end EPI.ActualNativeRegularProductPullback
