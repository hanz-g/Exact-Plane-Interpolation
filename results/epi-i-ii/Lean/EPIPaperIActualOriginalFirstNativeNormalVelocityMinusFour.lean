import EPIPaperIActualOriginalFirstNativeNormalVelocityRestriction
import EPIPaperIActualOriginalFirstJHOneMinusFour

/-! The actual original same E and V.equation velocity obstruction is
transported to the literal native O(-4) of that normalization. The
two actual restriction equivalences are aligned by equality of their
native derived-map values, not by choosing a new jet quotient. This
does not assert equality with the geometric disk extension class. -/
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

theorem actual_original_first_native_normal_velocity_minus_four
    (V : LocalDisk.Cover Y s) (d : Separated (specialList e)) (L : FiberEquation.Limit V W)
    (E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hE : E.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V)
    (hMap : (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
      actualOriginalMarkedSexticToPlane K e) :
    let M := originalFirstNormalWeightedLine K e
    let v := site (point e)
    let P := ProjCoordinates.space K 1
    let O₄ := Proj.twistingSheaf (homogeneousSubmodule (Fin 2) K) (-4)
    let _ : (central e).Over (Spec (CommRingCat.of K)) := ⟨family (specialList e)⟩
    let _ : P.Over (Spec (CommRingCat.of K)) := ⟨ProjCoordinates.ground K 1⟩
    let j : P ⟶ central e := E.inv ≫ (FiberEquation.center V).subschemeι
    let _ : IsClosedImmersion j :=
      inferInstanceAs (IsClosedImmersion (E.inv ≫ (FiberEquation.center V).subschemeι))
    ∃ hj : j.IsOver (Spec (CommRingCat.of K)),
      let _ : j.IsOver (Spec (CommRingCat.of K)) := hj
      let N := (Scheme.Modules.pullback j).obj M
      let b := actualOriginalFirstNormalizedJRestrictionIso K V E hMap
      let f := BiranII.atSites (ordersOf J) v (J.1.toNat+1)
      ∃ (eJ : Cohomology M 1 ≃ₗ[K] (BiranII.Targets K (ordersOf J) ⧸ LinearMap.range f))
        (eN : Cohomology M 1 ≃ₗ[K] Coker v J)
        (r : Cohomology M 1 ≃ₗ[K] Cohomology N 1)
        (r₄ : Cohomology M 1 ≃ₗ[K] Cohomology O₄ 1)
        (T : Motion K →ₗ[K] Cohomology O₄ 1)
        (B : Cohomology O₄ 1 ≃ₗ[K] Dual K (Quadratics K)),
        eN = eJ.trans (actualNormalPackedJetCokernelEquiv K v J) ∧
        (∀ x, r x = nativeCohomologyPushforwardBaseLinearEquiv j K N 1
          (cohomologyMapBaseLinear K (central e) (nativePushPullLineUnit j M) 1 x)) ∧
        r₄ = r.trans (cohomologyBaseLinearEquivOfIso K b 1) ∧
        (∀ x, r₄ x = cohomologyMapBaseLinear K P b.hom 1
          (nativeCohomologyPushforwardBaseLinearEquiv j K N 1
            (cohomologyMapBaseLinear K (central e) (nativePushPullLineUnit j M) 1 x))) ∧
        T = r₄.toLinearMap.comp (eN.symm.toLinearMap.comp (normal v (affine V.equation))) ∧
        Function.Surjective T ∧ Module.finrank K (LinearMap.ker T) = 17 ∧
        (∀ w : Motion K, T w = 0 ↔ sexticLift v (affine V.equation) w) ∧
        (∀ w : Motion K, T w = r₄ (eJ.symm ((LinearMap.range f).mkQ
          ((packTarget K (ordersOf J)).symm (localJets v J (velocityData (affine V.equation) w)))))) ∧
        (∀ (w : Motion K) (g : R K), g ∈ sections v Cusp.quartic →
          ∀ q : Quadratics K, residualRelation (point e) 4 2 1 g q.val →
            B (T w) q = functional e (scale g (velocityData (affine V.equation) w))) := by
  intro M v P O₄ oX oP j hClosed
  let _ : (central e).Over (Spec (CommRingCat.of K)) := oX
  let _ : P.Over (Spec (CommRingCat.of K)) := oP
  let _ : IsClosedImmersion j := hClosed
  obtain ⟨hj,hV⟩ := actual_original_first_native_normal_velocity_restriction K V d L E hE
  refine ⟨hj,?_⟩
  let _ : j.IsOver (Spec (CommRingCat.of K)) := hj
  obtain ⟨eJ,eN,r,T₀,B₀,hE₀,hr,hT,hSur,hKer,hLift,hJets,hPair⟩ := hV
  obtain ⟨_hj₄,r₄,hr₄,_hFin,_hDim⟩ := actual_original_first_J_HOne_minus_four K V d L E hE hMap
  let N := (Scheme.Modules.pullback j).obj M
  let b := actualOriginalFirstNormalizedJRestrictionIso K V E hMap
  let e₄ : Cohomology N 1 ≃ₗ[K] Cohomology O₄ 1 := cohomologyBaseLinearEquivOfIso K b 1
  have hAlign : r₄ = r.trans e₄ := by
    apply LinearEquiv.ext
    intro x
    change r₄ x = e₄ (r x)
    exact (hr₄ x).trans
      (((cohomologyBaseLinearEquivOfIso_apply K b 1 (r x)).trans
        (congrArg (cohomologyMapBaseLinear K P b.hom 1) (hr x))).symm)
  let T : Motion K →ₗ[K] Cohomology O₄ 1 := e₄.toLinearMap.comp T₀
  let B : Cohomology O₄ 1 ≃ₗ[K] Dual K (Quadratics K) := e₄.symm.trans B₀
  have hKer' : LinearMap.ker T = LinearMap.ker T₀ := by
    ext w
    change e₄ (T₀ w) = 0 ↔ T₀ w = 0
    constructor
    · intro h
      exact e₄.injective (h.trans e₄.map_zero.symm)
    · intro h
      exact (congrArg e₄ h).trans e₄.map_zero
  refine ⟨eJ,eN,r,r₄,T,B,hE₀,hr,hAlign,hr₄,?_,e₄.surjective.comp hSur,?_,?_,?_,?_⟩
  · apply LinearMap.ext
    intro w
    change e₄ (T₀ w) = r₄ (eN.symm (normal v (affine V.equation) w))
    have hw : T₀ w = r (eN.symm (normal v (affine V.equation) w)) :=
      DFunLike.congr_fun hT w
    exact (congrArg e₄ hw).trans (DFunLike.congr_fun hAlign _).symm
  · exact (congrArg (fun C : Submodule K (Motion K) => Module.finrank K C) hKer').trans hKer
  · intro w
    change (w ∈ LinearMap.ker T) ↔ _
    rw [hKer',LinearMap.mem_ker]
    exact hLift w
  · intro w
    exact (congrArg e₄ (hJets w)).trans (DFunLike.congr_fun hAlign _).symm
  · intro w g hg q hq
    change B₀ (e₄.symm (e₄ (T₀ w))) q = _
    rw [e₄.symm_apply_apply]
    exact hPair w g hg q hq

end
end EPI.Incidence.Coble.FirstNormalNativeLine
