import BiranIINativeRankTwoProjectiveBundleCharts
import BiranIINativeHirzebruchIntegralRuling
import BiranIINativeAffineAcyclicChartPullbackAllDegree
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic

/-! Actual all-degree cohomology of the pullback of any invertible
sheaf along the original Hirzebruch ruling. No Leray degeneration
or matrix of cohomology dimensions is supplied: the exact P¹
Cartesian charts from the actual rank-two bundle yield the actual
direct image and higher acyclicity by the already verified native
all-degree theorem. -/
namespace BiranII.NativeHirzebruchPullbackCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open EPI.ActualOpenDualFrame
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchIntegralRuling
open BiranII.NativeRankTwoProjectiveBundleCharts
open BiranII.NativeAffineAcyclicChartPullbackAllDegree
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_hirzebruch_pullback_all_degree
    (k : Type u) [Field k] (h : ℕ)
    (N : InvertibleSheaf (projectiveLine k)) (n : ℕ) :
    let _ : (nativeHirzebruchSurface k h).Over (Spec (.of k)) :=
      ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
    Nonempty (Cohomology ((Scheme.Modules.pullback (nativeHirzebruchRuling k h)).obj N.obj) n
      ≃ₗ[k] Cohomology N.obj n) := by
  classical
  let P := projectiveLine k
  let E := nativeHirzebruchRankTwo k h
  let F := nativeHirzebruchBundle k h
  let X := nativeHirzebruchSurface k h
  let π : X ⟶ P := nativeHirzebruchRuling k h
  let _ : X.Over (Spec (.of k)) := ⟨π ≫ (P ↘ Spec (.of k))⟩
  let _ : π.IsOver (Spec (.of k)) := ⟨rfl⟩
  let _ : IsIntegral X := (actual_native_hirzebruch_integral_ruling k h).1
  have hN : HasNativeCofinalFrames N.obj := by
    obtain ⟨ι,W,hW,e⟩ := (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover
        (X := P) (M := N.obj)).mp N.property
    intro U x hx
    have hmem : x ∈ ⨆ i,W i := hW.iSup_eq_top.ge (Opens.mem_top x)
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hmem
    obtain ⟨eᵢ⟩ := e i
    exact ⟨W i ⊓ U,inf_le_right,⟨hi,hx⟩,⟨restrictNativeFrame N.obj (homOfLE inf_le_left) eᵢ⟩⟩
  obtain ⟨C,hC,hB⟩ := actual_native_fixed_rank_two_affine_bases E
  change Nonempty (Cohomology ((Scheme.Modules.pullback π).obj N.obj) n ≃ₗ[k]
    Cohomology N.obj n)
  refine actual_native_affine_acyclic_chart_pullback_all_degree k π N.obj hN C hC ?_ n
  intro i V hV
  obtain ⟨b⟩ := hB i V hV
  obtain ⟨j,H⟩ := actual_native_rank_two_projective_bundle_cartesian_chart F V b
  let R := Γ(P,V.val)
  let Z := projectiveLine R
  let q : Z ⟶ Spec R := TauCeti.SymmetricAlgebra.projToSpec R (Fin 2 → R)
  refine ⟨Z,q,j,H,?_,?_⟩
  · exact projectiveLine.isIso_appTop_over R
  · intro l
    let _ : Subsingleton (Cohomology (InvertibleSheaf.trivial Z).obj (l+1)) :=
      projectiveLine.subsingleton_cohomology_succ_trivial R l
    exact (trivialCohomologyBaseLinearEquiv R Z (l+1)).symm.toEquiv.subsingleton

end
end BiranII.NativeHirzebruchPullbackCohomology
