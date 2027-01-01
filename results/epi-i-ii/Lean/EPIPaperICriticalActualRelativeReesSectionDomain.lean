import EPIPaperICriticalActualRelativeReesChart
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The exact affine structures needed for top sections of the original DVR Rees:
the true Rees scheme is integral and the original DVR coordinate ring is
integrally closed. Not true by this argument on the mod-t² layer. -/
namespace EPIPaperI.CriticalActualRelativeReesSectionDomain

open AlgebraicGeometry MvPolynomial
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open HomogeneousLocalization
open scoped BigOperators

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

private theorem original_axis_ne_zero (p : Marks k) (i : Fin 10) (a : Fin 2) :
    axis p i a ≠ 0 := by
  intro h
  let e := MvPolynomial.eval (R := Base k) (fun _ : Fin 2 ↦ EPIOneMarkedRees.markCoordinate (p i) a + 1)
  have hv := congrArg (fun f : Plane k ↦ e f) h
  have he : e (axis p i a) = 1 := by
    change MvPolynomial.eval _ (X a - C (EPIOneMarkedRees.markCoordinate (p i) a)) = 1
    rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, add_sub_cancel_left]
  exact one_ne_zero (he.symm.trans (hv.trans (map_zero e)))

theorem original_denominator_ne_zero (p : Marks k) (i : Fin 10) (a : Fin 2) :
    denominator p i a ≠ 0 := by
  change separator p i * axis p i a ≠ 0
  exact mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ original_axis_ne_zero p j (differenceAxis p i j)))
    (original_axis_ne_zero p i a)

theorem original_relative_rees_isIntegral (p : Marks k) :
    IsIntegral (Proj (reesAlgebra.grade (center p))) := by
  let G := reesAlgebra.grade (center p)
  let a := degreeOne p 0 0
  have ha : a ≠ 0 := by
    intro h
    have hc := congrArg (fun q : reesAlgebra (center p) ↦
      (q : Polynomial (Plane k)).coeff 1) h
    apply original_denominator_ne_zero p 0 0
    change (Polynomial.monomial 1 (denominator p 0 0)).coeff 1 = (0 : Polynomial (Plane k)).coeff 1 at hc
    rw [Polynomial.coeff_monomial_same, Polynomial.coeff_zero] at hc
    exact hc
  have hm : a ∈ HomogeneousIdeal.irrelevant G :=
    HomogeneousIdeal.mem_irrelevant_of_mem G Nat.one_pos (degreeOne_mem p 0 0)
  have hb : HomogeneousIdeal.irrelevant G ≠ ⊥ := by
    intro h
    exact ha (show a ∈ (⊥ : HomogeneousIdeal G) from h ▸ hm)
  have irr : IrreducibleSpace (Proj G) :=
    (irreducibleSpace_def _).mpr <| IsGenericPoint.isIrreducible <| Set.eq_univ_of_forall fun y ↦
      (ProjectiveSpectrum.le_iff_mem_closure G ⟨⊥, Ideal.isPrime_bot, mt le_bot_iff.mp hb⟩ y).mp
        (bot_le (a := y.asHomogeneousIdeal))
  have (i : _) : AlgebraicGeometry.IsReduced ((Proj.affineOpenCover G).openCover.X i) :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (Away G _))))
  have : AlgebraicGeometry.IsReduced (Proj G) :=
    .of_openCover _ (Proj.affineOpenCover G).openCover
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem original_relative_DVR_plane_integrallyClosed (k : Type u) [Field k] :
    IsIntegrallyClosed (Plane k) :=
  UniqueFactorizationMonoid.instIsIntegrallyClosed

end
end EPIPaperI.CriticalActualRelativeReesSectionDomain
