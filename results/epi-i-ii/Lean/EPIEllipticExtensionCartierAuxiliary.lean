import EPIEllipticExtensionRepack
import EPIEllipticExtensionTransverseProjection
import EPIPaperICommonLatticeTraceDegree

/-! The canonical section of the dual of an effective Cartier ideal with its actual cokernel on the closed subscheme. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {A B M N : X.Modules} {F : X.Modules ≌ X.Modules}

open MonoidalCategory TauCeti.AlgebraicGeometry
variable {I : X.IdealSheafData}


abbrev pointQuotient (c : I.IsEffectiveCartier) :=
  c.toInvertibleSheaf.dual.obj ⊗ I.pushforwardSubscheme

def pointRow (c : I.IsEffectiveCartier) : ExtRow (unitLine X) (pointQuotient c) :=
  let L := c.toInvertibleSheaf
  repack _ (I.shortExact_tensor_toPushforwardSubscheme L.dual.obj)
    (L.evaluationDualIso.symm ≪≫ β_ L.obj L.dual.obj)
    (ρ_ L.dual.obj)

theorem pointRow_middle (c : I.IsEffectiveCartier) :
    (pointRow c).E = c.toInvertibleSheaf.dual.obj := rfl

theorem pointRow_section (c : I.IsEffectiveCartier) :
    (pointRow c).i = (c.toInvertibleSheaf.evaluationDualIso.symm ≪≫
      β_ c.toInvertibleSheaf.obj c.toInvertibleSheaf.dual.obj).hom ≫
        (c.toInvertibleSheaf.dual.obj ◁ I.sheafι) ≫ (ρ_ _).hom := rfl

end
end EPI.ExtRow
