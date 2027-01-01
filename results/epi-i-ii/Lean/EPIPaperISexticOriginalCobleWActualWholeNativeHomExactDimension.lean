import EPIPaperISexticOriginalCobleWActualNamedHomLinearThroughObjects
import EPIPaperISexticOriginalCobleDVRSecondActualWNamedHZeroExactBox

/-! Exact dimension of the ENTIRE native W Hom space of the original
extension geometry, as distinct from the image of the extending
lattice. The abstract linear comparison does not choose a physical
polynomial frame or assert any of the marked rank conditions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeExplicitScalarTop EPI.ProductTwistCoefficientBox
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev kW := originalActualGlobalFieldScalar K (originalCobleSecondWToK K (v K))
private abbrev H (d t : ℕ) := originalCobleWNativeExtendingHomDegree d t
private abbrev M (d t : ℕ) := D K (v K) (z K) d t
private abbrev N (h : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K (v K) (z K) h q
theorem original_Coble_W_whole_native_Hom_exact_box (d t h : ℕ)
    (hh : H d t=(h:ℤ)) :
    letI : Module K (A K (v K) t ⟶ B K (v K) d) := originalCobleExtensionWHomModule K (v K) d t
    Nonempty ((A K (v K) t ⟶ B K (v K) d) ≃ₗ[K] coefficientBox K h (d/6)) := by
  let _ := originalCobleExtensionWHomModule K (v K) d t
  let _ := actualNativeTopModule (kW K) (M K d t)
  let _ := originalActualWNamedHZeroModule K h (d/6)
  obtain ⟨e⟩ := original_Coble_W_actual_named_Hom_linear_through_objects K d t
  let eD : M K d t ≅ N K h (d/6) :=
    eqToIso (congrArg (fun n : ℤ => N K n (d/6)) hh)
  exact ⟨e.trans ((actualNativeTopIsoLinearEquiv (kW K) eD).trans
    (originalActualWNamedHZeroCoefficientBoxIso K h (d/6)))⟩

theorem original_Coble_W_whole_native_Hom_finrank (d t h : ℕ)
    (hh : H d t=(h:ℤ)) :
    letI : Module K (A K (v K) t ⟶ B K (v K) d) := originalCobleExtensionWHomModule K (v K) d t
    FiniteDimensional K (A K (v K) t ⟶ B K (v K) d) ∧
      Module.finrank K (A K (v K) t ⟶ B K (v K) d)=(h+1)*(d/6+1) := by
  let _ : Module K (A K (v K) t ⟶ B K (v K) d) := originalCobleExtensionWHomModule K (v K) d t
  obtain ⟨e⟩ := original_Coble_W_whole_native_Hom_exact_box K d t h hh
  let f := e.trans (coefficientBoxLinearEquiv K h (d/6))
  exact ⟨FiniteDimensional.of_injective f.toLinearMap f.injective,
    e.finrank_eq.trans (coefficientBox_finrank K h (d/6))⟩

theorem original_Coble_W_whole_native_Hom_negative_eq_zero (d t : ℕ)
    (hh : H d t<0) (s : A K (v K) t ⟶ B K (v K) d) : s=0 := by
  let _ : Module K (A K (v K) t ⟶ B K (v K) d) := originalCobleExtensionWHomModule K (v K) d t
  let _ : Module K Γ(M K d t,⊤) := actualNativeTopModule (kW K) (M K d t)
  obtain ⟨e⟩ := original_Coble_W_actual_named_Hom_linear_through_objects K d t
  apply e.injective
  exact (original_actual_W_named_HZero_negative_eq_zero K (H d t) (d/6) hh (e s)).trans
    e.map_zero.symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
