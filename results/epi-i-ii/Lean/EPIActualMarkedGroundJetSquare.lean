import EPIActualNativeGroundEvaluation
import EPIActualNativeConnectingValue
import BiranIIFullRosterJetCokernel
import BiranIISelectedOriginalWeightedJetSquare

/-! The evaluation on the single closed product of all marked ideals,
on the original label type and over the original ground field. -/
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

theorem full_jet_square
    (k : Type u) [Field k] (D : ℕ) {E : Scheme.{u}} [E.Over (Spec (CommRingCat.of k))]
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) [IsIso w]
    (hGround : w ≫ Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) =
      CategoryTheory.over E (Spec (CommRingCat.of k)))
    {ι : Type v} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ E))
    (p : ι → k × k) (n : ι → ℕ) (hc : ∀ a, IsClosedImmersion (m a))
    (hm : ∀ a, m a ≫ (w ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (p a)))) ≫ xZeroParameterization k)
    (hd : Pairwise (fun a b => Disjoint (((m a).ker).support : Set ↥E) (((m b).ker).support : Set ↥E))) :
    let Q := (pullback w).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ))
    let I := ∏ i, (m i).ker ^ n i
    HasNativeCofinalFrames Q →
      ∃ (a : Γ(Q,⊤) ≃ₗ[k] Lower k (D+1))
        (b : Γ(nativePushPullLine I.subschemeι Q,⊤) ≃ₗ[k] Targets k n),
        ∀ x, b (nativeActualGroundSectionsMap k (nativePushPullLineUnit I.subschemeι Q) x) =
          atSites n p (D+1) (a x) := by
  intro Q I hQ
  obtain ⟨u,l⟩ := ground_tuple_square k Finset.univ (fun i => (m i).ker) n I rfl hd Q hQ
  obtain ⟨a,b,t⟩ := actual_selected_original_weighted_jet_square k D w hGround
    Finset.univ m p n hc hm
  refine ⟨a.symm,u.trans (b.trans (fullRosterJetTargetsEquiv k n)),fun x => ?_⟩
  have q := t (a.symm x)
  rw [a.apply_symm_apply] at q
  rw [LinearEquiv.trans_apply,l,LinearEquiv.trans_apply,q]
  exact actual_full_roster_jet_target_square k n p (D+1) _

end
end EPI.ActualNormalConnecting
