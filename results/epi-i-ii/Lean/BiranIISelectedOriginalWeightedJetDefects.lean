import BiranIISelectedOriginalWeightedJetSquare
import BiranIINativeLinearKernelCokernelSquare

/-! Both kernel and cokernel of the true selected native weighted
closed evaluation are those of the literal original atSites map,
using the actual common marked square. Derived H¹ identification
is a distinct step, not asserted here. -/
namespace BiranII.SelectedOriginalWeightedJetDefects
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.SelectedOriginalWeightedJetSquare BiranII.OriginalTauFirstPlaneLabels
open BiranII.NativeWeightedLineKernel BiranII.NativeClosedLineDiagram
open BiranII.NativeLinearKernelCokernelSquare EPILinearEquivCokernelOfSquare
open BiranII EPIOneMarkedRees EPI.PolynomialJet
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_selected_original_weighted_jet_defects
    (k : Type u) [Field k] (D : ℕ) {E : Scheme.{u}} [E.Over (Spec (CommRingCat.of k))]
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) [IsIso w]
    (hGround : w ≫ Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) =
      CategoryTheory.over E (Spec (CommRingCat.of k)))
    {ι : Type v} (s : Finset ι) (m : ι → (Spec (CommRingCat.of k) ⟶ E))
    (p : ι → k × k) (n : ι → ℕ) (hc : ∀ a, IsClosedImmersion (m a))
    (hm : ∀ a, m a ≫ (w ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (p a)))) ≫ xZeroParameterization k) :
    let Q := (pullback w).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ))
    let f := nativeGroundWeightedTupleEval k s (fun a => (m a).ker) n Q
    let g := BiranII.atSites (fun a : s => n a.val) (fun a : s => p a.val) (D+1)
    Nonempty (LinearMap.ker f ≃ₗ[k] LinearMap.ker g) ∧
      Nonempty (((∀ a : s, Γ(nativePushPullLine (((m a.val).ker ^ n a.val).subschemeι) Q,⊤)) ⧸
        LinearMap.range f) ≃ₗ[k] ((BiranII.Targets k (fun a : s => n a.val)) ⧸ LinearMap.range g)) := by
  intro Q f g
  obtain ⟨a,b,h⟩ := actual_selected_original_weighted_jet_square k D w hGround s m p n hc hm
  have hSquare (x : Γ(Q,⊤)) : b (f x) = g (a.symm x) := by
    simpa only [a.apply_symm_apply] using h (a.symm x)
  have hRange : (LinearMap.range f).map b.toLinearMap = LinearMap.range g := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨a.symm x,(hSquare x).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨f (a x),⟨a x,rfl⟩,h x⟩
  exact ⟨⟨nativeLinearKernelEquivOfSquare f g a.symm b hSquare⟩,
    ⟨Submodule.Quotient.equiv (LinearMap.range f) (LinearMap.range g) b hRange⟩⟩

end
end BiranII.SelectedOriginalWeightedJetDefects
