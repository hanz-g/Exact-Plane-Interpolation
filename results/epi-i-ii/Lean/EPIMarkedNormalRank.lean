import EPIPaperIActualOriginalFirstNativeWeightedGeometry
import EPIPaperIActualSelectedMarkedNormalHOneCokernel
import BiranIINativeFin3WeightedJetCokernel
import EPIPaperIRealizedOnBlowup
import EPICanonicalNormalRead

/-! Identify the dimensions of the normal groups on the very same
surface that carries the moving marks. The roster can be arbitrary. -/
namespace EPI.Incidence.Coble.Hartogs
noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.FirstNormalNativeWeight
open EPI.ActualSiteTensorSection
open BiranII.NativeWeightedSelectedGeometryCertificate BiranII.OriginalTauFirstPlaneLabels BiranII
open EPIOneMarkedRees EPI.PolynomialJet
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u

open EPI.Incidence.Coble.Normal EPI.ActualNormalConnecting
open MonoidalCategory BiranII.NativeFin3WeightedJetCokernel
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {v : Ten → K × K}

theorem surface_coker (e : Function.Injective v) (a : Div) :
    Nonempty (Cohomology (strict v a) 1 ≃ₗ[K] Coker v a) := by
  let W := coordinates v
  let Q := (Scheme.Modules.pullback (tauFirstPlaneIso K).inv).obj
    (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K) (a.1.toNat : ℤ))
  let H := ExceptionalWeight.weight W (ordersOf a)
  let M := siteTensor ((Scheme.Modules.pullback (down W)).obj Q) H.sheaf
  let w := (tauFirstPlaneIso K).inv
  let _ : IsIso w := inferInstanceAs (IsIso (tauFirstPlaneIso K).inv)
  let m (i : Ten) := markedPoint (W i)
  let I := originalFirstBaseWeight W (ordersOf a)
  have hGround : w ≫ Proj.toSpecCoeff (R := K)
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K) = ProjectiveMarks.base K :=
    (actual_original_first_native_tau_plane_mark_readback K (v 0)).1
  have hc (i : Ten) : IsClosedImmersion (m i) := ProjectiveMarks.closed_point (W i)
  have hm (i : Ten) : m i ≫ (w ≫ (tauFirstPlaneIso K).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (v i)))) ≫
        xZeroParameterization K :=
    (actual_original_first_native_tau_plane_mark_readback K (v i)).2
  have hg := actual_original_first_native_weighted_geometry K W (separate e) a.1.toNat (ordersOf a)
  obtain ⟨_,eN,_⟩ := actual_selected_marked_normal_HOne_cokernel K a (BlowCenter.family W)
    (ProjectiveMarks.base K) (down W) M w hGround m v hc hm I hg
  obtain ⟨q⟩ := actual_native_fin3_to_tau_first_pulled_twist_iso K a.1.toNat
  let hq : upstairs W a.1.toNat ≅ (Scheme.Modules.pullback (down W)).obj Q :=
    (Scheme.Modules.pullback (down W)).mapIso q
  let j₀ : upstairs W a.1.toNat ⊗ H.sheaf ≅
      (Scheme.Modules.pullback (down W)).obj Q ⊗ H.sheaf := hq ⊗ᵢ Iso.refl H.sheaf
  let j : strict v a ≅ M := j₀ ≪≫ SheafOfModules.tensorUnderlyingIso _ H.sheaf
  exact ⟨(cohomologyBaseLinearEquivOfIso K j 1).trans eN⟩

theorem normal_coker (e : Function.Injective v) (a : Div) (C : Realized K (strict v a)) :
    let _ := overClosed K C.ideal
    Nonempty (C.group ≃ₗ[K] Coker v a) := by
  let _ := overClosed K C.ideal
  obtain ⟨j⟩ := surface_coker e a
  exact ⟨C.readActual.symm.trans j⟩

end
end EPI.Incidence.Coble.Hartogs
