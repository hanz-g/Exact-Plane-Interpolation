import BiranIIActualOriginalMarkedTowerFixedWeightedIdeal
import BiranIIOriginalPlaneNonnegativeEulerInputs

/-! The literal weighted line on an actual arbitrary marked plane tower:
using its actual total exceptional Cartier ideal, identify every chosen
representative of the exact original degree class with the actual
pullback of the plane twist tensored with that same ideal. No direct
image or global section telescope is needed for this identification. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalPlaneNonnegativeEulerInputs
open BiranII.NativeCofinalLineOfficialInvertible
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_marked_tower_weighted_line_identification
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (hRoster : OriginalMarkedTotalTransformRoster k T H E)
    (a : Fin n → ℕ) (Z : X.IdealSheafData) (hZ : Z.IsEffectiveCartier)
    (hZClass : mk hZ.toInvertibleSheaf = ∏ i, E i ^ (-(a i : ℤ)))
    (d : ℕ) (L : InvertibleSheaf X)
    (hL : mk L = H^(d : ℤ) * ∏ i, E i ^ (-(a i : ℤ))) :
    let P := originalPlane k
    let g : X ⟶ P := originalMarkedTowerDown T
    let Q : P.Modules := Proj.twistingSheaf (grade k) (d : ℤ)
    Nonempty (L.obj ≅ siteTensor ((AlgebraicGeometry.Scheme.Modules.pullback g).obj Q)
      Z.sheaf) := by
  classical
  intro P g Q
  obtain ⟨_hGround,_hDom,_hProper,_hMarks,hH,_J,_hJ,_hClass,_hSupport⟩ :=
    actual_original_marked_total_transform_ideal_roster hRoster
  have hH' : H = LineBundleClass.pullback g (originalPlaneHyperplaneClass k) := hH
  have hFr : HasNativeCofinalFrames Q := actual_original_plane_nonnegative_cofinal k d
  let QB : InvertibleSheaf P := ⟨Q,actual_native_cofinal_line_isInvertible Q hFr⟩
  have hQB : mk QB = originalPlaneHyperplaneClass k ^ (d : ℤ) :=
    actual_original_plane_twist_class k d
  let C : InvertibleSheaf X :=
    InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback g).obj QB) hZ.toInvertibleSheaf
  have hC : mk C = H^(d : ℤ) * ∏ i, E i ^ (-(a i : ℤ)) := by
    change mk (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback g).obj QB)
      hZ.toInvertibleSheaf) = _
    have hPB : mk ((InvertibleSheaf.pullback g).obj QB) =
        LineBundleClass.pullback g (mk QB) := (LineBundleClass.pullback_mk g QB).symm
    rw [mk_tensorProduct,hPB,hQB,LineBundleClass.pullback_zpow,← hH',hZClass]
  change Nonempty (L.obj ≅ C.obj)
  exact mk_eq_mk_iff.mp (hL.trans hC.symm)

end
end BiranII.JointOrdinary
