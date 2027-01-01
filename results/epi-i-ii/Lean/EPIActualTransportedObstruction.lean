import EPIActualJetBoundary
import EPIPaperIActualNormalPackedJetCokernel

/-! The actual long exact sequence and the obstruction map on local
polynomials, compared before passing to velocities. -/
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

open EPI.Incidence EPI.Incidence.Marked EPI.Incidence.Coble EPI.Incidence.Coble.Normal
open EPIShared.ActualAtSitesMatrix

variable {k : Type u} [Field k] {E : Scheme.{u}}
  [E.Over (Spec (CommRingCat.of k))] {U : Type u} [AddCommGroup U] [Module k U]

/-- The defining square on sections, and the action of the actual
connecting arrow in the same coordinates. -/
def FromBoundary (p : Ten → k × k) (d : Div) (I : E.IdealSheafData) (Q : E.Modules)
    (c : LocalData k →ₗ[k] U) : Prop :=
  ∃ (f : U ≃ₗ[k] Cohomology (siteTensor Q I.sheaf) 1)
    (a : Γ(Q,⊤) ≃ₗ[k] Lower k (d.1.toNat+1))
    (b : Γ(nativePushPullLine I.subschemeι Q,⊤) ≃ₗ[k] Targets k (ordersOf d))
    (h : nativeIdealLineMultiplication I Q ≫ nativePushPullLineUnit I.subschemeι Q = 0)
    (t : (ShortComplex.mk (nativeIdealLineMultiplication I Q)
        (nativePushPullLineUnit I.subschemeι Q) h).ShortExact),
    (∀ x, b (nativeActualGroundSectionsMap k (nativePushPullLineUnit I.subschemeι Q) x) =
      atSites (ordersOf d) p (d.1.toNat+1) (a x)) ∧
    ∀ z, f (c z) = cohomologyδBaseLinear k E t 0 1 rfl
      ((cohomologyZeroBaseLinearEquiv k E (nativePushPullLine I.subschemeι Q)).symm
        (b.symm ((packTarget k (ordersOf d)).symm (localJets p d z))))

theorem transported (p : Ten → k × k) (d : Div) (I : E.IdealSheafData) (Q : E.Modules)
    (f : U ≃ₗ[k] Cohomology (siteTensor Q I.sheaf) 1)
    (h : ∃ e, represents p (ordersOf d) d.1.toNat I Q e) :
    ∃ (c : LocalData k →ₗ[k] U) (g : U ≃ₗ[k] Coker p d),
      FromBoundary p d I Q c ∧
      (∀ z, g (c z) = obstruction p d z) ∧
      ∀ z, c z = 0 ↔ Fill p d z := by
  obtain ⟨e,a,b,h₀,t,s,r⟩ := h
  let G := actualNormalPackedJetCokernelEquiv k p d
  let g := (f.trans e).trans G
  let c := g.symm.toLinearMap.comp (obstruction p d)
  have hc (z) : g (c z) = obstruction p d z := g.apply_symm_apply _
  refine ⟨c,g,⟨f,a,b,h₀,t,s,?_⟩,hc,fun z => ?_⟩
  · intro z
    apply (e.trans G).injective
    change g (c z) = G (e _)
    rw [hc,r,LinearEquiv.apply_symm_apply]
    exact (actual_normal_obstruction_packed_jet_value k p d z).symm
  · rw [← obstruct_iff,← hc,map_eq_zero_iff _ g.injective]

end
end EPI.ActualNormalConnecting
