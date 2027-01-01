import EPIPaperISexticOriginalCobleDVRSecondActualGlobalWProductReadback
import EPIPaperISexticOriginalCobleOppositeActualWeightedSpaceLinear
import EPIPaperISexticOriginalCobleManuscriptSystemLinear

/-! One actual extending native morphism gives one original weighted
W polynomial and one unique opposite polynomial. The readback is
the actual canonical chart, not an arbitrary polynomial choice. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox EPI.ProductTwistLaurentBounds
open scoped AlgebraicGeometry Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
private abbrev R (d t h : ℕ)
    (degree : (h : ℤ)=6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)) :=
  originalCobleActualGlobalWProductChartReadback K d t h degree

def originalCobleActualExtendingPolynomial
    (d t h : ℕ) (degree : (h : ℤ)=6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ))
    (m : A K t ⟶ B K d) : OriginalCobleOldWeightedPolynomialSpace K h (d/6) t := by
  let r := R K d t h degree
  let s := (AW K).map m
  refine ⟨r.at00 s,?_,?_⟩
  · intro i j hij
    exact product_twist_coeff_zero_of_outside (r.at00 s) (r.atYInfinity s) (r.atZInfinity s)
      h (d/6) (r.horizontal_matches s) (r.vertical_matches s) hij
  · exact original_coble_actual_global_W_readback_branch_orders K d t h degree m

def originalCobleActualExtendingOppositePolynomial
    (d t h p : ℕ) (u₀ : ℤ)
    (degree : (h : ℤ)=6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ))
    (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=d/6+20*h)
    (m : A K t ⟶ B K d) : OriginalCobleOppositeWeightedPolynomialSpace K h p u₀ :=
  originalCobleActualInverseWeightedSpaceLinear K h (d/6) p t u₀ ht hN
    (originalCobleActualExtendingPolynomial K d t h degree m)

theorem original_Coble_actual_extending_poly_readback
    (d t h : ℕ) (degree : (h : ℤ)=6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ))
    (m : A K t ⟶ B K d) :
    (originalCobleActualExtendingPolynomial K d t h degree m).val =
      (R K d t h degree).at00 ((AW K).map m) := rfl

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
