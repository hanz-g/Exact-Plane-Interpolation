import EPIActualNativeNormalizedProductRefinement

/-! Package the known normalized transition on a fixed actual closed
overlap. Smaller physical opens are handled by one generic field
consumer; the huge original W module need not be unfolded there. -/
noncomputable section
namespace EPI.ActualNativeProductFrameReplacement
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

structure NativeNormalizedProductOverlapData {X : Scheme.{u}}
    (A B : X.Modules) (H : X.Opens) (q : ℕ) where
  lowerAmbient : O H.toScheme ≅ A.restrict H.ι
  upperAmbient : O H.toScheme ≅ A.restrict H.ι
  lowerTarget : O H.toScheme ≅ B.restrict H.ι
  upperTarget : O H.toScheme ≅ B.restrict H.ι
  ratio : Γ(H.toScheme,⊤)
  transition :
    (replaceNativeProductHorizontalFrame upperAmbient lowerAmbient upperTarget).hom =
      (O H.toScheme).globalSectionsSmul (ratio^q) ≫
        (replaceNativeProductHorizontalFrame lowerAmbient lowerAmbient lowerTarget).hom

variable {X : Scheme.{u}} {A B : X.Modules} {H T : X.Opens} {q : ℕ}

def NativeNormalizedProductOverlapData.lowerRefinedFrame
    (D : NativeNormalizedProductOverlapData A B H q) (l : T ≤ H)
    (c : O T.toScheme ≅ A.restrict T.ι) : O T.toScheme ≅ B.restrict T.ι :=
  replaceNativeProductHorizontalFrame (restrictNativeFrame A (homOfLE l) D.lowerAmbient) c
    (restrictNativeFrame B (homOfLE l) D.lowerTarget)

def NativeNormalizedProductOverlapData.upperRefinedFrame
    (D : NativeNormalizedProductOverlapData A B H q) (l : T ≤ H)
    (c : O T.toScheme ≅ A.restrict T.ι) : O T.toScheme ≅ B.restrict T.ι :=
  replaceNativeProductHorizontalFrame (restrictNativeFrame A (homOfLE l) D.upperAmbient) c
    (restrictNativeFrame B (homOfLE l) D.upperTarget)

theorem NativeNormalizedProductOverlapData.refinedTransition
    (D : NativeNormalizedProductOverlapData A B H q) (l : T ≤ H)
    (c₀ c₁ : O T.toScheme ≅ A.restrict T.ι) (r : Γ(T.toScheme,⊤))
    (hc : c₁.hom = (O T.toScheme).globalSectionsSmul r ≫ c₀.hom) :
    (D.upperRefinedFrame l c₁).hom =
      (O T.toScheme).globalSectionsSmul (((X.homOfLE l).appTop D.ratio)^q*r) ≫ (D.lowerRefinedFrame l c₀).hom := by
  have h := actual_native_normalized_product_transition_on_refinement l
    D.lowerAmbient D.upperAmbient D.lowerAmbient D.lowerTarget D.upperTarget (D.ratio^q) D.transition c₀ c₁ r hc
  rw [map_pow] at h
  exact h

end EPI.ActualNativeProductFrameReplacement
