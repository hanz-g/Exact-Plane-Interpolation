import EPIPaperIActualOriginalFirstNativeNormalVelocity
import EPIPaperIActualOriginalFirstSexticRestrictionCohomologyData

/-! The actual original twenty-coordinate velocity classes land, by the actual native
restriction, in H¹ of the same supplied old sextic normalization. The polynomial is V.equation
itself. Both native quotient equivalences eJ/eN come from the same chosen old H¹ proof. This
does not identify the target with O(-4), nor assert the geometric normal-extension equality for
a transverse disk. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.SmoothFiber
open EPI.Incidence.Coble.Cusp EPI.Incidence.Image
open EPI.ActualSiteTensorSection BiranII.OriginalTauFirstPlaneLabels BiranII
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedImmersionCohomology
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix Module
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {W : Ten → Fin 2 → PowerSeries K}

theorem actual_original_first_native_normal_velocity_restriction
    (V : LocalDisk.Cover Y s) (d : Separated (specialList e)) (L : FiberEquation.Limit V W)
    (E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hE : E.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V) :
    let M := originalFirstNormalWeightedLine K e
    let v := site (point e)
    let _ : (central e).Over (Spec (CommRingCat.of K)) := ⟨family (specialList e)⟩
    let _ : (ProjCoordinates.space K 1).Over (Spec (CommRingCat.of K)) :=
      ⟨ProjCoordinates.ground K 1⟩
    let j : ProjCoordinates.space K 1 ⟶ central e := E.inv ≫ (FiberEquation.center V).subschemeι
    let _ : IsClosedImmersion j :=
      inferInstanceAs (IsClosedImmersion (E.inv ≫ (FiberEquation.center V).subschemeι))
    ∃ hj : j.IsOver (Spec (CommRingCat.of K)),
      let _ : j.IsOver (Spec (CommRingCat.of K)) := hj
      let N := (Scheme.Modules.pullback j).obj M
      let f := BiranII.atSites (ordersOf J) v (J.1.toNat+1)
      ∃ (eJ : Cohomology M 1 ≃ₗ[K] (BiranII.Targets K (ordersOf J) ⧸ LinearMap.range f))
        (eN : Cohomology M 1 ≃ₗ[K] Coker v J)
        (r : Cohomology M 1 ≃ₗ[K] Cohomology N 1)
        (T : Motion K →ₗ[K] Cohomology N 1)
        (B : Cohomology N 1 ≃ₗ[K] Dual K (Quadratics K)),
        eN = eJ.trans (actualNormalPackedJetCokernelEquiv K v J) ∧
        (∀ x, r x = nativeCohomologyPushforwardBaseLinearEquiv j K N 1
          (cohomologyMapBaseLinear K (central e) (nativePushPullLineUnit j M) 1 x)) ∧
        T = r.toLinearMap.comp (eN.symm.toLinearMap.comp (normal v (affine V.equation))) ∧
        Function.Surjective T ∧ Module.finrank K (LinearMap.ker T) = 17 ∧
        (∀ w : Motion K, T w = 0 ↔ sexticLift v (affine V.equation) w) ∧
        (∀ w : Motion K, T w = r (eJ.symm ((LinearMap.range f).mkQ
          ((packTarget K (ordersOf J)).symm (localJets v J (velocityData (affine V.equation) w)))))) ∧
        (∀ (w : Motion K) (g : R K), g ∈ sections v Cusp.quartic →
          ∀ q : Quadratics K, residualRelation (point e) 4 2 1 g q.val →
            B (T w) q = functional e (scale g (velocityData (affine V.equation) w))) := by
  intro M v oX oJ j hClosed
  let _ : (central e).Over (Spec (CommRingCat.of K)) := oX
  let _ : (ProjCoordinates.space K 1).Over (Spec (CommRingCat.of K)) := oJ
  let _ : IsClosedImmersion j := hClosed
  obtain ⟨hj,hData⟩ := actual_original_first_sextic_rational_restriction_cohomology_data K V d L E hE
  refine ⟨hj,?_⟩
  let _ : j.IsOver (Spec (CommRingCat.of K)) := hj
  obtain ⟨_h0,_hC0,_hF,_hD,r,hr⟩ := hData
  obtain ⟨eJ,eN,T,B,hE₀,_hFinite,_hDim,hT,hSur,hKer,hLift,hJets,hPair⟩ :=
    actual_original_first_native_normal_velocity K e V.sextic
  let N := (Scheme.Modules.pullback j).obj M
  let T' : Motion K →ₗ[K] Cohomology N 1 := r.toLinearMap.comp T
  let B' : Cohomology N 1 ≃ₗ[K] Dual K (Quadratics K) := r.symm.trans B
  have hKer' : LinearMap.ker T' = LinearMap.ker T := by
    ext w
    change r (T w) = 0 ↔ T w = 0
    constructor
    · intro h
      exact r.injective (h.trans r.map_zero.symm)
    · intro h
      exact (congrArg r h).trans r.map_zero
  refine ⟨eJ,eN,r,T',B',hE₀,hr,?_,r.surjective.comp hSur,?_,?_,?_,?_⟩
  · exact congrArg (fun A : Motion K →ₗ[K] Cohomology M 1 => r.toLinearMap.comp A) hT
  · exact (congrArg (fun C : Submodule K (Motion K) => Module.finrank K C) hKer').trans hKer
  · intro w
    change (w ∈ LinearMap.ker T') ↔ _
    rw [hKer',LinearMap.mem_ker]
    exact hLift w
  · intro w
    exact congrArg r (hJets w)
  · intro w g hg q hq
    change B (r.symm (r (T w))) q = _
    rw [r.symm_apply_apply]
    exact hPair w g hg q hq

end
end EPI.Incidence.Coble.FirstNormalNativeLine
