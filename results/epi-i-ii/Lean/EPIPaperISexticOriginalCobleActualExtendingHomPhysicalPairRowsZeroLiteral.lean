import EPIPaperISexticOriginalCobleActualExtendingHomPhysicalPairRowsZero

/-! Unconditional actual original paired-row vanishing for every
extending Hom in Paper I. Choose one actual Γ_A common data and
one genuine cubic per original marked E_i, not independent branch
scalars. The resulting row is exactly the unique linear (13.5)
inverse of the same canonical finite W polynomial. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev AW := Scheme.Modules.pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  Scheme.Modules.pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
private abbrev p₀ : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev P₀ (d t : ℕ) := originalCobleWCanonicalActualFramedPolynomialCell K d t p₀
private abbrev read (d t : ℕ) (m : A K t ⟶ B K d) :=
  originalCobleActualWPolynomialReadback K (v K) d t (P₀ K d t) ((AW K).map m)
private abbrev a (i : ActualE0PairIndex) (b : Bool) := originalCobleEulerAllBranchParameter K (b,i)
private abbrev H (i : ActualE0PairIndex) (b : Bool) := paramPolynomial (RingHom.id K) (a K i b) (formA K)
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev R (i : ActualE0PairIndex) := originalCobleCubicOtherBranchProduct K i
private abbrev ell (d : ℕ) := originalCobleActualPlaneCutXzeroScalar K d
private abbrev Cubic (i : Fin 10) := OriginalCobleEiPhysicalCubicCalibrationData K (v K) i

theorem literal_actual_extending_Hom_physical_pair_rows_zero
    (d t h p : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=d/6+20*h)
    (m : A K t ⟶ B K d) (F : OriginalCobleOldWeightedPolynomialSpace K h (d/6) t)
    (hF : F.val=read K d t m) :
    originalCobleOppositeManuscriptPairRowsLinear K h p t (d%6) u₀
      (originalCobleActualInverseWeightedSpaceLinear K h (d/6) p t u₀ ht hN F).val=0 :=
  original_Coble_actual_extending_Hom_physical_pair_rows_zero K d t h p u₀ ht hN m F hF
end EPIPaperISexticProj.E0AlgebraicSpecialization
