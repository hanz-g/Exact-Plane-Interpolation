import BiranIIActualOriginalMarkedTowerWeightedLineIdentification
import BiranIIActualOriginalMarkedTowerNativeStructureDirectImage
import BiranIINativeWeightedLineDirectImage
import BiranIINativeIsoGroundGlobalSections

/-! II Lemma 10.2: actual pointwise H⁰ on the original arbitrary marked
tower as sections of a twist tensored with ONE fixed ideal on the original
plane. Separate the actual line identification from the native direct
image and use the exact same Z,K in every degree. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open BiranII.OriginalPlaneNonnegativeEulerInputs
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeIdealDirectImage BiranII.NativeWeightedLineDirectImage
open BiranII.NativeIsoGroundGlobalSections BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_marked_tower_weighted_line_hZero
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
    let K : P.IdealSheafData := Z.map g
    let Q : P.Modules := Proj.twistingSheaf (grade k) (d : ℤ)
    let _ : P.Over (Spec (.of k)) := ⟨Proj.toSpecCoeff (grade k)⟩
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    let S : P.Modules := siteTensor Q K.sheaf
    Nonempty (Γ(L.obj,⊤) ≃ₗ[k] Γ(S,⊤)) := by
  classical
  intro P g K Q overP overX S
  let _ : P.Over (Spec (.of k)) := overP
  let _ : X.Over (Spec (.of k)) := overX
  obtain ⟨hGround,_hDom,hProper,_hMarks,_hH,_J,_hJ,_hClass,_hSupport⟩ :=
    actual_original_marked_total_transform_ideal_roster hRoster
  let _ : IsProper g := hProper
  let _ : g.IsOver (Spec (.of k)) := ⟨hGround⟩
  have hStruct : IsIso (nativeStructureDirectImage g) :=
    actual_original_marked_tower_native_structure_direct_image T
  obtain ⟨eH,_hIncl⟩ := actual_native_ideal_direct_image_over_structure g Z hStruct
  have hFr : HasNativeCofinalFrames Q := actual_original_plane_nonnegative_cofinal k d
  have hLine : Nonempty (L.obj ≅ siteTensor ((AlgebraicGeometry.Scheme.Modules.pullback g).obj Q)
      Z.sheaf) :=
    actual_original_marked_tower_weighted_line_identification hRoster a Z hZ hZClass d L hL
  obtain ⟨eL⟩ := hLine
  obtain ⟨eD⟩ := actual_native_weighted_line_direct_image g Q Z K L.obj hFr eL eH
  change Nonempty (Γ(L.obj,⊤) ≃ₗ[k] Γ(siteTensor Q K.sheaf,⊤))
  exact ⟨(nativeActualPushforwardGlobalSectionsEquiv k g L.obj).symm.trans
    (nativeActualModuleIsoGroundSections k eD)⟩

end
end BiranII.JointOrdinary
