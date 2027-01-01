import BiranIINativeCanonicalGammaJetComparison
import BiranIIOriginalSecondSelectedStrictWeightedCohomology
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The same actual selected component, through its checked ground-line
comparison, carries the original canonical local derived gamma cokernel.
No new marking, zero H1 premise, or numerical calculation. -/
namespace BiranII.NativeSelectedComponentGammaHOneDefect
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeCanonicalGammaJetComparison BiranII.NativeGroundLineCohomologyComparison
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_selected_component_gamma_HOne_finite_defect
    (k : Type u) [Field k] {B Q : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of k)) (rQ : Q ⟶ Spec (CommRingCat.of k))
    (L : B.Modules) (N : Q.Modules)
    {ι : Type w} (s : Finset ι) (p : ι → k × k) (n : ι → ℕ) (D : ℕ)
    (hGamma : NativeCanonicalGammaJetComparison k rB L s p n D)
    (hC : GroundLineCohomologyComparison k rB rQ L N) :
    let _ : Q.Over (Spec (CommRingCat.of k)) := ⟨rQ⟩
    let f := BiranII.atSites (fun a : s => n a.val) (fun a : s => p a.val) (D+1)
    let T := BiranII.Targets k (fun a : s => n a.val)
    Nonempty (Cohomology N 1 ≃ₗ[k] (T ⧸ LinearMap.range f)) ∧
    Module.Finite k (Cohomology N 1) ∧
      Module.finrank k (Cohomology N 1) + Module.finrank k (LinearMap.range f) =
        BiranII.jetLength (fun a : s => n a.val) := by
  let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
  let _ : Q.Over (Spec (CommRingCat.of k)) := ⟨rQ⟩
  let f := BiranII.atSites (fun a : s => n a.val) (fun a : s => p a.val) (D+1)
  let T := BiranII.Targets k (fun a : s => n a.val)
  obtain ⟨eGamma⟩ : Nonempty (Cohomology L 1 ≃ₗ[k] (T ⧸ LinearMap.range f)) := hGamma
  obtain ⟨eC⟩ : Nonempty (Cohomology L 1 ≃ₗ[k] Cohomology N 1) := hC 1
  let E := eC.symm.trans eGamma
  let _ : Module.Finite k T :=
    Module.Finite.equiv (EPIShared.ActualAtSitesMatrix.packTarget k (fun a : s => n a.val)).symm
  let _ : Module.Finite k (T ⧸ LinearMap.range f) := inferInstance
  refine ⟨⟨E⟩,Module.Finite.equiv E.symm,?_⟩
  exact (congrArg (fun z : ℕ => z + Module.finrank k (LinearMap.range f)) E.finrank_eq).trans
    ((LinearMap.range f).finrank_quotient_add_finrank.trans
      (BiranII.target_dimension k (fun a : s => n a.val)))

end
end BiranII.NativeSelectedComponentGammaHOneDefect
