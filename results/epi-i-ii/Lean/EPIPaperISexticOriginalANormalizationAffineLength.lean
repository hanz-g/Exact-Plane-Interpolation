import EPIPaperISexticOriginalANormalizationImageRingAction
import Mathlib.RingTheory.Length

/-! Total finite length of the actual normalization quotient on the original
A-chart. This does not assert that there is no defect off this chart. -/
noncomputable section
open scoped BigOperators

namespace EPIPaperISexticProj

open scoped EPIPaperISexticProj.OriginalANormalizationActions
attribute [local instance] MvPolynomial.gradedAlgebra

-- The product action on its codomain is fixed using the same residue map;
-- the factor modules may have different actions by R.
private theorem residueProduct_length {R F ι : Type*} [CommRing R] [Field F]
    [Fintype ι] (ρ : ι → R →+* F) (hρ : ∀ i, Function.Surjective (ρ i)) :
    @Module.length R (ι → F) _ _ (@Algebra.toModule R (ι → F) _ _ (RingHom.pi ρ).toAlgebra) =
      (Fintype.card ι : ℕ∞) := by
  let E : ι → Type _ := fun _ => F
  let coordinate (i : ι) : Module R (E i) :=
    @Algebra.toModule R (E i) _ _ (ρ i).toAlgebra
  let product : Module R (∀ i, E i) := @Pi.module ι E R _ _ coordinate
  let canonical : Module R (∀ i, E i) :=
    @Algebra.toModule R (∀ i, E i) _ _ (RingHom.pi ρ).toAlgebra
  have hmodule : product = canonical :=
    Module.ext' _ _ fun _ _ => rfl
  have hadd :
      @Module.length R (∀ i, E i) _ _ product =
        ∑ i, @Module.length R (E i) _ _ (coordinate i) :=
    @Module.length_pi_of_fintype R _ ι _ E _ coordinate
  have hone (i : ι) : @Module.length R (E i) _ _ (coordinate i) = 1 := by
    let : Algebra R (E i) := (ρ i).toAlgebra
    have hr : Function.Surjective (algebraMap R (E i)) := hρ i
    have hs : @IsSimpleModule R _ (E i) _ (coordinate i) :=
      (isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective (M := E i) hr).mpr
        inferInstance
    exact @Module.length_eq_one R (E i) _ _ (coordinate i) hs
  calc
    _ = @Module.length R (∀ i, E i) _ _ product :=
      congrArg (fun m : Module R (∀ i, E i) => @Module.length R (∀ i, E i) _ _ m)
        hmodule.symm
    _ = ∑ i, @Module.length R (E i) _ _ (coordinate i) := hadd
    _ = _ := by simp [hone]

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- Total length over the actual affine image ring, for the original
normalization quotient with its already established residue action. -/
theorem originalANormalizationCokernel_affineLength :
    Module.length (AffineImageRing K) (OriginalANormalizationCokernelR K) = 10 := by
  have hr (i : ActualE0PairIndex) : Function.Surjective (originalAMarkedResidue K i) :=
    fun c => ⟨algebraMap K (AffineImageRing K) c, actualAffineImageParamRead_scalar K _ _ c⟩
  have hW : Module.length (AffineImageRing K) (ActualE0PairIndex → K) =
      (Fintype.card ActualE0PairIndex : ℕ∞) :=
    residueProduct_length (originalAMarkedResidue K) hr
  have hc : Fintype.card ActualE0PairIndex = 10 := by
    change Fintype.card (Fin 2 × Fin 5) = 10
    simp [Fintype.card_prod]
  exact ((originalANormalizationCokernelEquivR K).length_eq.trans hW).trans
    (congrArg (fun n : ℕ => (n : ℕ∞)) hc)

end EPIPaperISexticProj
