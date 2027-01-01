import BiranIISecondRelativeTagCoverCore

namespace BiranII.SecondRelativeTagArrows
open AlgebraicGeometry CategoryTheory
open BiranII.OriginalFirstCenterRelativeIndex BiranII.SecondRelativeTagCover
set_option autoImplicit false
noncomputable section
universe u w

variable {X : Scheme.{u}} {ι : Type w} (U : ι → X.Opens) (W : X.Opens)

def tagBaseArrow {a b : FirstCenterTag U W} (f : a ⟶ b) :
    a.baseOpen.toScheme ⟶ b.baseOpen.toScheme :=
  X.homOfLE (FirstCenterTag.baseOpen_mono f.le)

theorem tagBaseArrow_over {a b : FirstCenterTag U W} (f : a ⟶ b) :
    tagBaseArrow U W f ≫ b.baseOpen.ι = a.baseOpen.ι :=
  X.homOfLE_ι (FirstCenterTag.baseOpen_mono f.le)

variable (hCover : W ⊔ (⨆ a, U a) = ⊤)

instance tagOpenCover_category : Category (tagOpenCover U W hCover).I₀ :=
  inferInstanceAs (Category (FirstCenterTag U W))

instance tagOpenCover_small [Finite ι] : Small.{u} (tagOpenCover U W hCover).I₀ :=
  inferInstanceAs (Small.{u} (FirstCenterTag U W))

instance tagOpenCover_thin : Quiver.IsThin (tagOpenCover U W hCover).I₀ :=
  fun a b => @Preorder.subsingleton_hom (FirstCenterTag U W)
    (inferInstance : Preorder (FirstCenterTag U W)) (a : FirstCenterTag U W) (b : FirstCenterTag U W)

end
end BiranII.SecondRelativeTagArrows
