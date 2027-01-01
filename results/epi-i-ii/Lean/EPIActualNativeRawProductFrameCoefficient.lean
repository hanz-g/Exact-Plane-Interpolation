import EPIActualNativeProductFrameReplacement
import EPIActualNativeAmbientHomFrameValue

/-! The actual raw target and canonical replaced target differ by
the literal raw-to-canonical ambient scalar. This is the direction
needed by the original finite polynomial coefficient normalization;
do not independently invert or rename the selected frame. -/
noncomputable section
namespace EPI.ActualNativeProductFrameReplacement
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualNativeFrameCoefficient
open EPI.ActualNativeAmbientHomCoefficientOverlap
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_raw_product_frame_value_of_horizontal_scalar
    {X : Scheme.{u}} {A B : X.Modules} (U : X.Opens)
    (a c : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι)
    (r : Γ(X,U))
    (ha : a.hom = (O U.toScheme).globalSectionsSmul (U.topIso.inv r) ≫ c.hom) :
    ambientCompatibleFrameSection B U b =
      r • ambientCompatibleFrameSection B U (replaceNativeProductHorizontalFrame a c b) := by
  let d := replaceNativeProductHorizontalFrame a c b
  let S := (O U.toScheme).globalSectionsSmul (U.topIso.inv r)
  have hB : b.hom = S ≫ d.hom := by
    change b.hom = S ≫ ((c.hom ≫ a.inv) ≫ b.hom)
    calc
      _ = (a.hom ≫ a.inv) ≫ b.hom := by rw [a.hom_inv_id,Category.id_comp]
      _ = (S ≫ c.hom ≫ a.inv) ≫ b.hom := congrArg (fun m => (m ≫ a.inv) ≫ b.hom) ha
      _ = S ≫ ((c.hom ≫ a.inv) ≫ b.hom) := by simp only [Category.assoc]
  -- Both target frame sections are read by the same actual ambient frameHom.
  let s := ambientCompatibleFrameSection B U b
  let t := ambientCompatibleFrameSection B U d
  have hs : frameHom B U s = b.hom := ambientCompatibleFrameSection_hom B U b
  have ht : frameHom B U (r • t) = S ≫ d.hom :=
    (frameHom_scalar_coefficient B U t r).trans
      (congrArg (S ≫ ·) (ambientCompatibleFrameSection_hom B U d))
  have h := hs.trans (hB.trans ht.symm)
  let H := B.restrict U.ι
  have hR : restrictedBasisSection B U s = restrictedBasisSection B U (r • t) :=
    H.unitHomEquivTop.symm.injective h
  let i : U.ι ''ᵁ (⊤ : U.toScheme.Opens) ⟶ U := homOfLE (U.ι_image_le ⊤)
  have hi : i = eqToHom U.ι_image_top := Subsingleton.elim _ _
  let _ : IsIso i := by rw [hi]; infer_instance
  exact (ConcreteCategory.bijective_of_isIso (B.presheaf.map i.op)).injective
    ((ConcreteCategory.bijective_of_isIso (B.restrictAppIso U.ι ⊤).inv).injective hR)

theorem actual_native_product_frame_replacement_Hom_coefficient
    {X : Scheme.{u}} {A B L : X.Modules} (m : L ⟶ B) (U : X.Opens)
    (a c : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι)
    (l : O U.toScheme ≅ L.restrict U.ι) (r : Γ(X,U))
    (ha : a.hom = (O U.toScheme).globalSectionsSmul (U.topIso.inv r) ≫ c.hom) :
    ambientNativeHomFrameCoefficient m U l (replaceNativeProductHorizontalFrame a c b) =
      ambientNativeHomFrameCoefficient m U l b * r := by
  let d := replaceNativeProductHorizontalFrame a c b
  let s := ambientCompatibleFrameSection B U d
  have hD := actual_native_ambient_Hom_frame_value m U l d
  have hB := actual_native_ambient_Hom_frame_value m U l b
  have hS := actual_native_raw_product_frame_value_of_horizontal_scalar U a c b r ha
  have hEq : ambientNativeHomFrameCoefficient m U l d • s =
      (ambientNativeHomFrameCoefficient m U l b * r) • s :=
    hD.symm.trans (hB.trans ((congrArg (ambientNativeHomFrameCoefficient m U l b • ·) hS).trans (smul_smul _ _ _)))
  let i : U ⟶ U := homOfLE le_rfl
  have hi : i = 𝟙 U := Subsingleton.elim _ _
  have hRes : B.presheaf.map i.op s = s := by
    rw [hi,op_id]
    exact ConcreteCategory.congr_hom (B.presheaf.map_id (op U)) s
  apply (ambientCompatibleFrameSection_bijective B U d U le_rfl).injective
  change _ • B.presheaf.map i.op s = _ • B.presheaf.map i.op s
  rw [hRes]
  exact hEq

end EPI.ActualNativeProductFrameReplacement
