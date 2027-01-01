import EPIPaperISexticOriginalCobleGammaJP20Cover
import EPIProjNegativeHomogeneousFrameCoefficient

/-! On the original punctured member of the Γ cover, actual
multiplication by P20 is bijective with inverse the actual 1/P20
frame. The old J is the same unit image, not merely isomorphic. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open EPI.ProjNegativeHomogeneousMultiplication
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleGammaBinaryP20Multiplication :=
  negativeHomogeneousMultiplication (grade K) (originalCobleGammaBranchPolynomialHomogeneous K)
    (originalCobleGammaBranchPolynomialHomogeneous_grade K)

theorem original_Coble_Gamma_J_native_range_on_P20_puncture
    (V : (Proj (grade K)).Opens) (hV : V ≤ originalCobleGammaBinaryP20PuncturedOpen K) :
    let m := originalCobleGammaBinaryP20Multiplication K
    let I := (originalCobleOldExceptionalIdeal K).comap (originalCobleGammaBinaryToOld K)
    Function.Injective (m.app V) ∧ Set.range (m.app V) = (I.sections V : Set Γ(Proj (grade K),V)) := by
  let P := originalCobleGammaBranchPolynomialHomogeneous K
  let hP := originalCobleGammaBranchPolynomialHomogeneous_grade K
  let hD : V ≤ Proj.basicOpen (grade K) P := hV.trans inf_le_left
  let J := (originalCobleOldExceptionalIdeal K).comap (originalCobleGammaBinaryToOld K)
  let e := negativeHomogeneousFrameLinearEquiv (grade K) hP hD
  let φ (s : Γ(Proj.twistingSheaf (grade K) (-20),V)) : Γ(Proj (grade K),V) :=
    (originalCobleGammaBinaryP20Multiplication K).app V s
  have hφ (s : Γ(Proj.twistingSheaf (grade K) (-20),V)) : φ s = e.symm s :=
    negativeHomogeneousMultiplication_app (grade K) P hP V s
  have hInj : Function.Injective φ := by
    intro a b h
    exact e.symm.injective ((hφ a).symm.trans (h.trans (hφ b)))
  have hSurj : Function.Surjective φ := by
    intro r
    exact ⟨e r,(hφ (e r)).trans (e.symm_apply_apply r)⟩
  have hJ : J.sections V = ⊤ :=
    original_Coble_Gamma_binary_old_ideal_unit_on_P20_puncture K V hV
  refine ⟨hInj,?_⟩
  change Set.range φ = (J.sections V : Set Γ(Proj (grade K),V))
  rw [hJ]
  exact (Set.range_eq_univ.mpr hSurj).trans
    (show (Set.univ : Set Γ(Proj (grade K),V)) = ((⊤ : Ideal Γ(Proj (grade K),V)) : Set Γ(Proj (grade K),V)) from rfl)

end EPIPaperISexticProj.E0AlgebraicSpecialization
