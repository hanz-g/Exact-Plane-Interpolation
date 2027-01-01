import BiranIIOriginalLabelledProjectiveSpace
import EPIActualPositiveProjTwistingAdjoint
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! The very same actual label-renaming morphism carries O(n) for
nonnegative n to O(n). Use the official Proj twisting adjoint along
the graded rename and the literal degree-one variable cover. -/
namespace BiranII.OriginalLabelledPositiveTwisting
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules BiranII.OriginalLabelledProjectiveSpace
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_labelled_positive_twisting_rename
    (k : Type u) [CommRing k] (n : ℕ) :
    Nonempty ((pullback (originalPlaneOrdinaryProjectiveIso k).hom).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 3) k) (n : ℤ)) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (n : ℤ)) := by
  let G := MvPolynomial.homogeneousSubmodule (Fin 3) k
  let H := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
  let ρ : G →+*ᵍ H := labelledProjectiveRename k originalPlaneLabelEquiv.symm
  have hs : Function.Surjective ρ :=
    (MvPolynomial.renameEquiv k originalPlaneLabelEquiv.symm).surjective
  let hp : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map ρ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective ρ hs
  have hEq : (originalPlaneOrdinaryProjectiveIso k).hom = Proj.map ρ hp := by
    change (labelledProjectiveIso k originalPlaneLabelEquiv).hom = Proj.map ρ hp
    exact labelled_projective_iso_hom k originalPlaneLabelEquiv hp
  let s : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
  have hdeg (i : Fin 3) : s i ∈ G 1 := MvPolynomial.X_mem_homogeneousSubmodule i
  have hCover : (⨆ i, Proj.basicOpen G (s i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G s (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  let _ : IsIso (Proj.actualPositiveTwistingArrow ρ hp n) :=
    Proj.actual_positive_twisting_arrow_isIso_of_degree_one_cover ρ hp n s hdeg hCover
  rw [hEq]
  exact ⟨asIso (Proj.actualPositiveTwistingArrow ρ hp n)⟩

end
end BiranII.OriginalLabelledPositiveTwisting
