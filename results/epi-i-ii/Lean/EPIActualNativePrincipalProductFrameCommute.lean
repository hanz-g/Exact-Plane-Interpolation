import EPIActualNativeGlobalPrincipalProductFrameValue

/-! Commute a principal regular ideal product while retaining exactly
the original inclusion and section. Transport the predicate, not a
dependent module iso expression. -/
noncomputable section
namespace EPI.ActualNativeRegularProductNormalLine
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def NativePrincipalIdealFrame {Y : Scheme.{u}} (H : Y.IdealSheafData) (s : Γ(Y,⊤)) : Prop :=
  ∃ e : O Y ≅ H.sheaf, e.hom ≫ H.sheafι = (O Y).globalSectionsSmul s

theorem native_principal_product_frame_commute {Y : Scheme.{u}}
    (I J : Y.IdealSheafData) (s : Γ(Y,⊤))
    (hT : ∃ eT : O Y ≅ (J*I).sheaf,
      eT.hom ≫ (J*I).sheafι = (O Y).globalSectionsSmul s) :
    ∃ e : O Y ≅ (I*J).sheaf,
      e.hom ≫ (I*J).sheafι = (O Y).globalSectionsSmul s := by
  have h : NativePrincipalIdealFrame (J*I) s = NativePrincipalIdealFrame (I*J) s :=
    congrArg (fun H : Y.IdealSheafData => NativePrincipalIdealFrame H s) (mul_comm J I)
  have h' : NativePrincipalIdealFrame (J*I) s := hT
  exact Eq.mp h h'

end EPI.ActualNativeRegularProductNormalLine
