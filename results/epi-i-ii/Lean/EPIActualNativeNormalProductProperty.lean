import EPIActualNativeRegularNormalProductAllFrames

/-! The exact normalized native normal product property, with the
per-frame readback separated from its existential global trivialization. -/
noncomputable section
namespace EPI.ActualNativeRegularProductNormalLine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularIdealProductSameInsertion
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open EPI.ActualSiteTensorSection EPI.ActualNativePullbackSections EPI.ActualPullbackOpenFrame
open EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def NativeNormalFrameReadback {X Y : Scheme.{u}}
    (f : X ⟶ Y) (I J : Y.IdealSheafData) (D : X.IdealSheafData) (s : Γ(Y,⊤))
    (e : O X ≅ siteTensor D.sheaf ((pullback f).obj J.sheaf))
    (U : Y.Opens) (a : O U.toScheme ≅ I.sheaf.restrict U.ι)
    (b : O U.toScheme ≅ J.sheaf.restrict U.ι)
    (c : O (f ⁻¹ᵁ U).toScheme ≅ D.sheaf.restrict (f ⁻¹ᵁ U).ι) : Prop :=
  actualNativeIncludedIdealValue I U (ambientCompatibleFrameSection I.sheaf U a) *
    actualNativeIncludedIdealValue J U (ambientCompatibleFrameSection J.sheaf U b) =
      Y.presheaf.map U.leTop.op s →
  D.sheafι.app (f ⁻¹ᵁ U) (ambientCompatibleFrameSection D.sheaf (f ⁻¹ᵁ U) c) =
    f.app U (I.sheafι.app U (ambientCompatibleFrameSection I.sheaf U a)) →
  e.hom.app (f ⁻¹ᵁ U) (1 : Γ(X,f ⁻¹ᵁ U)) =
    ambientCompatibleFrameSection (siteTensor D.sheaf ((pullback f).obj J.sheaf)) (f ⁻¹ᵁ U)
      (actualNativeOpenTensorPairFrame D.sheaf ((pullback f).obj J.sheaf) (f ⁻¹ᵁ U)
        c (pullbackOpenFrame f U J.sheaf b))

def NativeNormalProductAllFrameProperty {X Y : Scheme.{u}}
    (f : X ⟶ Y) (I J : Y.IdealSheafData) (D : X.IdealSheafData) (s : Γ(Y,⊤)) : Prop :=
  ∃ e : O X ≅ siteTensor D.sheaf ((pullback f).obj J.sheaf),
    ∀ (U : Y.Opens) (a : O U.toScheme ≅ I.sheaf.restrict U.ι)
      (b : O U.toScheme ≅ J.sheaf.restrict U.ι)
      (c : O (f ⁻¹ᵁ U).toScheme ≅ D.sheaf.restrict (f ⁻¹ᵁ U).ι),
      NativeNormalFrameReadback f I J D s e U a b c

theorem native_normal_product_property {X Y : Scheme.{u}}
    (f : X ⟶ Y) (I J : Y.IdealSheafData) (D : X.IdealSheafData)
    (hD : I.comap f = D) (hI : RegularPrincipalAroundEveryPoint I)
    (hJ : RegularPrincipalAroundEveryPoint J) (hR : RegularPrincipalAroundEveryPoint D)
    (s : Γ(Y,⊤))
    (hT : ∃ eT : O Y ≅ (I*J).sheaf,
      eT.hom ≫ (I*J).sheafι = (O Y).globalSectionsSmul s) :
    NativeNormalProductAllFrameProperty f I J D s := by
  obtain ⟨eT,heT⟩ := hT
  obtain ⟨e,he⟩ := actual_native_normal_product_iso_all_frame_values f I J D hD hI hJ hR s eT heT
  refine ⟨e,?_⟩
  intro U a b c
  exact he U a b c

end EPI.ActualNativeRegularProductNormalLine
