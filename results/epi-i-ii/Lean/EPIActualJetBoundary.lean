import EPIActualMarkedGroundJetSquare
import BiranIINativeWeightedSelectedDerivedCokernel
import BiranIIOriginalLabelledPlaneNativeQuotientLift

/-! The H¹ comparison remembers the actual evaluation square and
identifies every connecting class, including all representatives
of zero. Neither the source nor the target is inferred from rank. -/
namespace EPI.ActualNormalConnecting
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeHOneGlobalCokernel
open EPILinearEquivCokernelOfSquare
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
open BiranII.NativeClosedLineDiagram BiranII.NativeWeightedLineKernel
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPIOneMarkedRees EPI.PolynomialJet BiranII BiranII.FullRosterJetCokernel
open BiranII.OriginalTauFirstPlaneLabels BiranII.SelectedOriginalWeightedJetSquare
open EPIPaperI.CriticalProjectiveX0WeightFrame
attribute [local instance] MvPolynomial.gradedAlgebra
open BiranII.NativeClosedIdealLineExact BiranII.NativeIdealLineMultiplication
open BiranII.NativeWeightedSelectedDerivedImage BiranII.OriginalLabelledPlaneNativeQuotientLift

def represents {k : Type u} [Field k] {E : Scheme.{u}}
    [E.Over (Spec (CommRingCat.of k))] {ι : Type} (p : ι → k × k) (n : ι → ℕ) (D : ℕ)
    (I : E.IdealSheafData) (Q : E.Modules)
    (e : Cohomology (siteTensor Q I.sheaf) 1 ≃ₗ[k] linearCokernel (atSites n p (D+1))) : Prop :=
  ∃ (a : Γ(Q,⊤) ≃ₗ[k] Lower k (D+1))
    (b : Γ(nativePushPullLine I.subschemeι Q,⊤) ≃ₗ[k] Targets k n)
    (h : nativeIdealLineMultiplication I Q ≫ nativePushPullLineUnit I.subschemeι Q = 0)
    (t : (ShortComplex.mk (nativeIdealLineMultiplication I Q)
        (nativePushPullLineUnit I.subschemeι Q) h).ShortExact),
    (∀ x, b (nativeActualGroundSectionsMap k (nativePushPullLineUnit I.subschemeι Q) x) =
      atSites n p (D+1) (a x)) ∧
    ∀ z, e (cohomologyδBaseLinear k E t 0 1 rfl
      ((cohomologyZeroBaseLinearEquiv k E (nativePushPullLine I.subschemeι Q)).symm z)) =
        (LinearMap.range (atSites n p (D+1))).mkQ (b z)

theorem jet_boundary
    (k : Type u) [Field k] (D : ℕ) {E : Scheme.{u}} [IsIntegral E] [E.Over (Spec (CommRingCat.of k))]
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) [IsIso w]
    (hGround : w ≫ Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) =
      CategoryTheory.over E (Spec (CommRingCat.of k)))
    {ι : Type} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ E))
    (p : ι → k × k) (n : ι → ℕ) (hc : ∀ a, IsClosedImmersion (m a))
    (hm : ∀ a, m a ≫ (w ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (p a)))) ≫ xZeroParameterization k)
    (hd : Pairwise (fun a b => Disjoint (((m a).ker).support : Set ↥E) (((m b).ker).support : Set ↥E))) :
    let Q := (pullback w).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ))
    let I := ∏ i, (m i).ker ^ n i
    HasNativeCofinalFrames Q →
      ∃ e, represents p n D I Q e := by
  intro Q I hQ
  obtain ⟨a,b,s⟩ := full_jet_square k D w hGround m p n hc hm hd hQ
  have q : Subsingleton (Cohomology Q 1) :=
    actual_native_plane_quotient_lift_HOne_zero k Q hQ
      (actual_original_selected_plane_positive_quotient_lift k D w)
  obtain ⟨h,t⟩ := actual_native_closed_ideal_line_shortExact I Q hQ
  let S := ShortComplex.mk (nativeIdealLineMultiplication I Q)
    (nativePushPullLineUnit I.subschemeι Q) h
  let L := actualNativeHOneGlobalCokernelOfAcyclicMiddle k S t q
  let F := linearCokernelEquivOfSquare (nativeActualGroundSectionsMap k S.g)
    (atSites n p (D+1)) a b s
  refine ⟨L.symm.trans F,a,b,h,t,s,fun z => ?_⟩
  have r : L.symm (cohomologyδBaseLinear k E t 0 1 rfl
      ((cohomologyZeroBaseLinearEquiv k E S.X₃).symm z)) =
      (LinearMap.range (nativeActualGroundSectionsMap k S.g)).mkQ z :=
    L.symm_apply_eq.mpr (delta_on_section k S t q z).symm
  rw [LinearEquiv.trans_apply,r]
  rfl

end
end EPI.ActualNormalConnecting
