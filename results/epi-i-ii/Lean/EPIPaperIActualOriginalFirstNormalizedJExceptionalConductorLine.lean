import EPIPaperIActualOriginalFirstGlobalConductorSquareIdeal
import EPIActualNativeCartierLinePullbackInclusion

/-! The actual exceptional weight of the original old J line pulls
back to the literal conductor-square line on the SAME normalized
sextic. The isomorphism compares the actual pullback of the
exceptional ideal inclusion to the degree-forty multiplication map. -/
namespace EPI.Incidence.Coble.FirstNormalNativeConductor
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open AlgebraicGeometry.Scheme.IdealSheafData EPI.ProjNegativeHomogeneousMultiplication
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.FirstNormalNativeLine
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.LocalDisk
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] (e : FieldOfDefinition →+* K)
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {V : LocalDisk.Cover Y s}

/-- This is an isomorphism of native sheaves, with the actual
inclusion, not merely an equality of degrees or divisor classes. -/
theorem actual_original_first_normalized_J_exceptional_conductor_line
    (E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hν : (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
      actualOriginalMarkedSexticToPlane K e) :
    let j : ProjCoordinates.space K 1 ⟶ central e := E.inv ≫ (FiberEquation.center V).subschemeι
    let H := ExceptionalWeight.weight (specialList e) (ordersOf EPI.Incidence.Coble.J)
    ∃ b : Proj.twistingSheaf (markedBinaryGrade K) (-40) ≅
        (Scheme.Modules.pullback j).obj H.sheaf,
      b.hom ≫ (Scheme.Modules.pullback j).map H.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso j).hom =
          negativeHomogeneousMultiplication (markedBinaryGrade K) (D := 40)
            (EPI.Incidence.Image.conductor (point e)^2)
            (show EPI.Incidence.Image.conductor (point e)^2 ∈ markedBinaryGrade K 40 from
              (mem_homogeneousSubmodule _ _).mpr (actual_original_first_conductor_square_hom K e)) := by
  let j : ProjCoordinates.space K 1 ⟶ central e := E.inv ≫ (FiberEquation.center V).subschemeι
  let H := ExceptionalWeight.weight (specialList e) (ordersOf EPI.Incidence.Coble.J)
  let C := originalFirstConductorSquareIdeal K e
  have hEq : H.comap j = C := actual_original_first_J_weight_conductor_square_comap K e E hν
  have d : Separated (specialList e) := by
    intro i k hik
    have hn : specialList e i ≠ specialList e k := by
      intro h
      exact hik (sites_injective e (Prod.ext (congrFun h 0) (congrFun h 1)))
    obtain ⟨b,hb⟩ := Function.ne_iff.mp hn
    exact ⟨b,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hb.symm)⟩
  have hH : H.IsEffectiveCartier := ExceptionalWeight.cartier d _
  have hC : C.IsEffectiveCartier := actual_original_first_conductor_square_cartier K e
  obtain ⟨a,ha⟩ := actual_original_first_conductor_square_line K e
  obtain ⟨b,hb⟩ :=
    EPI.ActualNativeCartierLinePullbackInclusion.actual_native_cartier_line_pullback_with_inclusion j H C hEq hH hC a
  exact ⟨b,hb.trans ha⟩

end
end EPI.Incidence.Coble.FirstNormalNativeConductor
