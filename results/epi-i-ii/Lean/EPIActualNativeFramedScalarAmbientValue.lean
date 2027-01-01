import EPIActualNativeFramedScalarData
import EPIActualNativeAmbientHomFrameValue

/-! A native framed coefficient recorded as a genuine restricted
module-map equation reads the same scalar on the original ambient
section. This bridges the fixed actual F^q insertion directly,
without any replacement of the chosen basis. -/
noncomputable section
namespace EPI.ActualNativeFramedScalarData
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualNativeAmbientHomCoefficientOverlap
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_framed_scalar_ambient_value
    {X : Scheme.{u}} {M N : X.Modules} (m : M ⟶ N) (U : X.Opens)
    (r : Γ(X,U)) (b : NativeFramedCoefficient m U r) :
    m.app U (ambientCompatibleFrameSection M U b.sourceFrame) =
      r • ambientCompatibleFrameSection N U b.targetFrame := by
  let a := b.sourceFrame
  let c := b.targetFrame
  let k : Γ(U.toScheme,⊤) := U.topIso.inv r
  have hEnd : a.hom≫(restrictFunctor U.ι).map m≫c.inv = (O U.toScheme).globalSectionsSmul k := by
    calc
      _ = (a.hom≫(restrictFunctor U.ι).map m)≫c.inv := (Category.assoc _ _ _).symm
      _ = ((O U.toScheme).globalSectionsSmul k≫c.hom)≫c.inv := congrArg (·≫c.inv) b.coefficient
      _ = (O U.toScheme).globalSectionsSmul k := by rw [Category.assoc,c.hom_inv_id,Category.comp_id]
  have hUnit : (O U.toScheme).unitHomEquivTop ((O U.toScheme).globalSectionsSmul k)=k := by
    change ((O U.toScheme).globalSectionsSmul k).app (⊤ : U.toScheme.Opens) (1 : Γ(U.toScheme,⊤))=k
    exact (globalSectionsSmul_app_top_apply (O U.toScheme) k (1 : Γ(U.toScheme,⊤))).trans (mul_one k)
  have hK : ambientNativeHomFrameCoefficient m U a c = r :=
    (congrArg U.topIso.hom ((congrArg (O U.toScheme).unitHomEquivTop hEnd).trans hUnit)).trans
      (U.topIso.inv_hom_id_apply r)
  exact (actual_native_ambient_Hom_frame_value m U a c).trans
    (congrArg (fun x : Γ(X,U) => x • ambientCompatibleFrameSection N U c) hK)

end EPI.ActualNativeFramedScalarData
