import EPIPaperICommonNefEnds

/-! Twisting by an effective Cartier divisor decreases h² on a projective surface. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

variable [X.IsProjectiveOver K] {A B : LineBundleClass X}
  {I : X.IdealSheafData} (d : topologicalKrullDim X ≤ 2)


include d in
theorem subtract (c : I.IsEffectiveCartier) (B : LineBundleClass X) :
    betti K (B * mk c.toInvertibleSheaf) 0 ≤ betti K B 0 ∧
    betti K B 2 ≤ betti K (B * mk c.toInvertibleSheaf) 2 := by
  obtain ⟨L,rfl⟩ := mk_surjective B
  obtain ⟨z,h⟩ := actual_native_closed_ideal_line_shortExact I L.obj
    (EPI.ExtRow.Thickening.frames_line L)
  have a := finite_cohomology_of_isProper K L.obj 0
  have b := finite_cohomology_of_isProper K (L.tensorProduct c.toInvertibleSheaf).obj 2
  rw [← LineBundleClass.mk_tensorProduct,betti_mk,betti_mk,betti_mk,betti_mk]
  have f := supported K d c L
  have p := @ends K _ X _ _ h a b f
  exact p

end
end EPI.Incidence.Coble.GeometricNef
