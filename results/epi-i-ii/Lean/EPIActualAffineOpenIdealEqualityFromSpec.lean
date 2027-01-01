import EPIActualClosedAffinePullbackCoefficientKernel

/-! Equality of two actual pullback ideal sheaves on an affine open
immersion determines equality of their ideals in the actual ambient
affine open, not merely of their reduced supports. -/
noncomputable section
namespace EPI.ActualAffineOpenIdealEqualityFromSpec
open AlgebraicGeometry CategoryTheory
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_affine_open_ideal_eq_of_comap_eq
    {X Y : Scheme.{u}} [IsAffine X] (f : X ⟶ Y) [IsOpenImmersion f]
    (V : Y.affineOpens) (hf : f.opensRange = V.val)
    (I J : Y.IdealSheafData) (h : I.comap f = J.comap f) :
    I.ideal V = J.ideal V := by
  let A : X.affineOpens := ⟨⊤,isAffineOpen_top X⟩
  let B : Y.affineOpens := ⟨f ''ᵁ A.val,A.property.image_of_isOpenImmersion f⟩
  have he : B = V := Subtype.ext (f.image_top_eq_opensRange.trans hf)
  let e := (f.appIso A.val).commRingCatIsoToRingEquiv
  have hI : (I.comap f).ideal A = (I.ideal B).comap e.symm.toRingHom :=
    ideal_comap_of_isOpenImmersion I f A
  have hJ : (J.comap f).ideal A = (J.ideal B).comap e.symm.toRingHom :=
    ideal_comap_of_isOpenImmersion J f A
  have hB : I.ideal B = J.ideal B := e.symm.idealComapOrderIso.injective
    (hI.symm.trans ((congrArg (fun N : X.IdealSheafData => N.ideal A) h).trans hJ))
  exact (congrArg (fun U : Y.affineOpens => I.ideal U = J.ideal U) he).mp hB

end EPI.ActualAffineOpenIdealEqualityFromSpec
