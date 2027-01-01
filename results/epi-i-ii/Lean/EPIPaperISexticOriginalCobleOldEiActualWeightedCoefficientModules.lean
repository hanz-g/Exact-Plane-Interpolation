import EPIPaperISexticOriginalCobleOldEiCubicFactorPullbackFromUnion
import EPIPaperISexticOriginalCobleWholeOldEiForeignProductCanonicalUnit
import EPIActualNativeSiteTensorTrivialFactors
import EPIPaperISexticOriginalCobleWholeOldEiPlaneTwistCanonicalFrame

/-! Native weighted coefficient line in the original labelled old
exceptional fibre. The positive-divisor factors are the duals of
the actual pulled ideal modules, so this line is expressed by a
native Hom from their genuine site tensor product into the original
pulled plane twist. r=t-ℓ. The cubic factor uses the one common
Γ∪E_i trivialization and every foreign factor the actual inclusion.
This defines the coefficient line, not an assertion that a given
total-family jet has already descended to it. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperISexticProj Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeSiteTensorTrivialFactors
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev j (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev I (i : Fin 10) := originalCobleOldIndividualExceptionalIdeal K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev A (i : Fin 10) (r : ℕ) : (E K i).Modules :=
  (Scheme.Modules.pullback (p K i)).obj ((I K i)^r).sheaf
private abbrev F₀ (i : Fin 10) (t : ℕ) := originalCobleOldForeignWeightedIdeal K i (fun _ => t)
private abbrev F (i : Fin 10) (t : ℕ) : (E K i).Modules :=
  (Scheme.Modules.pullback (p K i)).obj (F₀ K i t).sheaf
private abbrev G (i : Fin 10) : (E K i).Modules :=
  (Scheme.Modules.pullback (p K i)).obj (D K i).sheaf

abbrev originalCobleOldEiActualWeightedSource
    (i : Fin 10) (r t k : ℕ) : (E K i).Modules :=
  nativeSiteTensor (E K i)
    (nativeSiteTensor (E K i) (A K i r) (F K i t)) (nativeSiteTensorPower (E K i) (G K i) k)

abbrev originalCobleOldEiActualWeightedTarget
    (i : Fin 10) (n : ℤ) : (E K i).Modules :=
  (Scheme.Modules.pullback (p K i)).obj
    ((Scheme.Modules.pullback (originalCobleGluedOldProjection K)).obj
      (Proj.twistingSheaf (planeGrade K) n))

def originalCobleOldEiActualWeightedSourceRemoveTrivialFactors
    (i : Fin 10) (r t k : ℕ) (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (j K i)).obj (D K i).sheaf) :
    originalCobleOldEiActualWeightedSource K i r t k ≅ A K i r := by
  let u := nativePulledIncludedIdeal (p K i) (F₀ K i t)
  have hu : IsIso u := original_coble_whole_old_Ei_foreign_weighted_product_canonical_module_unit
    K i (fun _ => t)
  let _ : IsIso u := hu
  let eF : F K i t ≅ O (E K i) := asIso u
  let eG : G K i ≅ O (E K i) := (originalCobleOldEiCubicFactorPullbackFrame K i eZ).symm
  exact nativeSiteTensorRemoveTwoTrivialFactors (E K i) (A K i r) (F K i t) (G K i) eF eG k

end EPIPaperISexticProj.E0AlgebraicSpecialization
