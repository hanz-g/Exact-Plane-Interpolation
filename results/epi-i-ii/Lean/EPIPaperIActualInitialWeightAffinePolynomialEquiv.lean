import EPIPaperIActualInitialWeightPairLocalPolynomialEquiv
import EPIPaperIActualInitialWeightAffineLayerSections

/-! On the actual affine weighted chart, reduced homogeneous forms are
the literal native cokernel sections, with the same numerator formula. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits Opposite MvPolynomial RingTheory.Sequence
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}}

/-- The degree-m homogeneous polynomial module of the actual curve
quotient on the original affine chart is exactly the sections of the
native weight successor layer, with the actual (t^r) readback. -/
theorem actual_native_weighted_affine_polynomial_equiv
    (A B : X.IdealSheafData) (hBA : B ≤ A) (U : X.affineOpens)
    (x t : Γ(X,U.val)) (ν m r : ℕ) (hr : r < ν)
    (hreg : IsWeaklyRegular Γ(X,U.val) [x,t])
    (hA : A.ideal U = initialWeightIdeal x t ν (ν*m+r))
    (hB : B.ideal U = initialWeightIdeal x t ν (ν*m+r+1)) :
    ∃ e : ((homogeneousSubmodule (Fin 2)
          (Γ(X,U.val) ⧸ Ideal.span ({x,t} : Set Γ(X,U.val))) m).restrictScalars Γ(X,U.val))
        ≃ₗ[Γ(X,U.val)] Γ(cokernel (B.sheafHomOfLE hBA),U.val),
      ∀ (F : homogeneousSubmodule (Fin 2) Γ(X,U.val) m)
        (a : Γ(A.sheaf,U.val)),
        A.sheafι.app U.val a = t^r*F.val.eval (initialWeightPair x t ν) →
        e (initialWeightPolynomialReduction (Ideal.span ({x,t} : Set Γ(X,U.val))) m F) =
          (cokernel.π (B.sheafHomOfLE hBA)).app U.val a := by
  obtain ⟨e,he⟩ := initialWeightPair_local_polynomial_equiv x t ν m r hr hreg
  obtain ⟨f,hf⟩ := actual_native_weighted_affine_layer_sections_equiv
    A B hBA U x t ν (ν*m+r) hA hB
  refine ⟨e ≪≫ₗ f.symm,?_⟩
  intro F a ha
  have hmem : A.sheafι.app U.val a ∈ initialWeightIdeal x t ν (ν*m+r) := by
    rw [← hA,← A.sections_eq_ideal U]
    exact A.sheafι_app_mem U.val a
  let b : initialWeightIdeal x t ν (ν*m+r) := ⟨A.sheafι.app U.val a,hmem⟩
  change f.symm (e (initialWeightPolynomialReduction
    (Ideal.span ({x,t} : Set Γ(X,U.val))) m F)) =
      (cokernel.π (B.sheafHomOfLE hBA)).app U.val a
  apply f.injective
  rw [f.apply_symm_apply]
  exact (he F b ha).trans (hf a b rfl).symm

end
end EPIPaperI.ActualInitialWeightIdeals
