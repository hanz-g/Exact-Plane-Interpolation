import BiranIIActualOriginalMarkedTotalTransformIdealRoster
import BiranIINativeSectionPrimeNonnegative
import BiranIIOriginalPlaneLinearInfinity
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus

/-! The original total hyperplane of an arbitrary actual finite
marked tower is nonnegative on every actual prime. The literal
tower projection and original hyperplane class from its native
roster are used, including infinitely near points. Choose an actual coordinate nonzero at the projected prime, and use
its native local chart generator to certify nonvanishing. The direct
single-section native prime theorem then supplies the intersection.
No global tensor cover or repeated Cartier/Weil proof. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open SchemeWeilDivisor
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalPlaneNonnegativeEulerInputs BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeSectionPrimeNonnegative BiranII.OriginalPlaneLinearInfinity
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_marked_tower_total_hyperplane_prime_nonnegative
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)}
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hdim : topologicalKrullDim X ≤ 2) {n : ℕ}
    {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (hRoster : OriginalMarkedTotalTransformRoster k T H E) :
    ∀ η : CodimensionOnePoint X, 0 ≤ classIntersectionNumber k X H (primeDivisorClass η) := by
  classical
  obtain ⟨_hg,_hDom,_hProper,_hMarks,hH,_hRest⟩ :=
    actual_original_marked_total_transform_ideal_roster hRoster
  let g := originalMarkedTowerDown T
  let P := originalPlane k
  let G := grade k
  let Q := Proj.twistingSheaf G 1
  let L : InvertibleSheaf P := ⟨Q,actual_native_cofinal_line_isInvertible Q
    (actual_original_plane_nonnegative_cofinal k 1)⟩
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible P L.obj := L.property
  let L' : InvertibleSheaf X := (InvertibleSheaf.pullback g).obj L
  have hPull : mk L' = H := by
    rw [hH]
    exact (LineBundleClass.pullback_mk g L).symm
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
    ((Scheme.Modules.pullback g).obj L.obj) := L'.property
  intro η
  let y : P := g (η : X)
  obtain ⟨i,hi⟩ := actual_original_plane_some_variable_not_mem k y
  let l : G 1 := ⟨MvPolynomial.X i,MvPolynomial.X_mem_homogeneousSubmodule i⟩
  let W : P.Opens := Proj.basicOpen G l.val
  have hy : y ∈ W := hi
  let s : Γ(L.obj,⊤) := Proj.toTwistingSheaf G (rfl : (1 : ℤ) = 1) ⊤ l
  have hRes : L.obj.presheaf.map W.leTop.op s =
      Proj.toTwistingSheaf G (rfl : (1 : ℤ) = 1) W l :=
    Proj.res_toTwistingSheaf (𝒜 := G) (rfl : (1 : ℤ) = 1) W.leTop l
  have hGen : Proj.toTwistingSheaf G (rfl : (1 : ℤ) = 1) W l =
      Proj.twistingSheaf.chartGenerator 1 l.val l.property W le_rfl :=
    Proj.twistingSheaf.toTwistingSheaf_eq_chartGenerator_one l.val l.property W le_rfl
  have hNV : L.obj.nonvanishingLocus (L.obj.presheaf.map W.leTop.op s) = W :=
    (congrArg (fun v : Γ(L.obj,W) => L.obj.nonvanishingLocus v) (hRes.trans hGen)).trans
      (Proj.twistingSheaf.nonvanishingLocus_chartGenerator 1 l.property W le_rfl)
  have hBoth : W ⊓ L.obj.nonvanishingLocus s = W :=
    (L.obj.nonvanishingLocus_map W.leTop s).symm.trans hNV
  have hm : y ∈ W ⊓ L.obj.nonvanishingLocus s := hBoth.symm ▸ hy
  have hs : g (η : X) ∈ L.obj.nonvanishingLocus s := (Opens.mem_inf.mp hm).2
  let t : Γ(L'.obj,⊤) := g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge s
  have htη : (η : X) ∈ L'.obj.nonvanishingLocus t := by
    change (η : X) ∈ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus
      (g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge s)
    rw [g.nonvanishingLocus_pullbackSectionsLE_top s]
    exact (g.mem_preimage (U := L.obj.nonvanishingLocus s) (x := (η : X))).mpr hs
  rw [←hPull]
  exact actual_native_section_prime_nonnegative k hdim L' η t htη

end
end BiranII.JointOrdinary
