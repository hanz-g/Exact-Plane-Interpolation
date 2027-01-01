import EPIPaperIOriginalBinaryTwistedNormalRow
import BiranIINativeCohomologyBiproductWarm
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Tactic.FinCases

/-! Paper I, Lemma 2.4: the actual middle of the twisted quadratic Euler row is a genuine native
pair of structure sheaves. Its actual base-linear cohomology decomposes as the two native
copies, in all degrees, via the already exact signed multiplication and actual tensor
equivalence. No acyclicity assumed or geometric obstruction chosen. -/
namespace EPIPaperI.OriginalBinaryTwistedDoubleCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open BiranII.NativeCohomologyBiproductWarm
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private def binaryBiprodToFin {C : Type*} [Category* C] [HasZeroMorphisms C]
    (M : C) [HasBinaryBiproduct M M] [HasBiproduct (fun _ : Fin 2 => M)] :
    M ⊞ M ≅ ⨁ (fun _ : Fin 2 => M) where
  hom := biproduct.lift fun j => if j = 0 then biprod.fst else biprod.snd
  inv := biprod.lift (biproduct.π (fun _ : Fin 2 => M) 0)
    (biproduct.π (fun _ : Fin 2 => M) 1)
  hom_inv_id := by
    apply biprod.hom_ext <;> simp [Category.assoc]
  inv_hom_id := by
    apply biproduct.hom_ext
    intro j
    fin_cases j <;> simp [Category.assoc]

local instance originalBinaryStructureBiproduct (K : Type u) [Field K] :
    HasBiproduct (fun _ : Fin 2 => O K) :=
  HasBiproduct.of_hasProduct _

variable (K : Type u) [Field K]

def originalBinaryTwistedDoubleToFin :
    T K (L K (-2) ⊞ L K (-2)) (L K 2) ≅ ⨁ (fun _ : Fin 2 => O K) := by
  let H := L K 2
  let A := L K (-2)
  let a : H ⊗ A ≅ 𝟙_ (J K).Modules := monoidalToNamed K H A ≪≫ plusMinusPair K
  let b : A ⊗ H ≅ 𝟙_ (J K).Modules := monoidalToNamed K A H ≪≫ minusPlusPair K
  let E := tensorRightEquivalenceOfIso a b
  let F : (J K).Modules ⥤ (J K).Modules := tensorRight H
  let _ : F.IsEquivalence := by
    change E.functor.IsEquivalence
    exact E.isEquivalence_functor
  let _ : PreservesBinaryBiproduct A A F := preservesBinaryBiproduct_of_preservesBinaryProduct F
  let c : F.obj A ≅ O K := monoidalToNamed K A H ≪≫ minusPlusPair K
  exact (monoidalToNamed K (A ⊞ A) H).symm ≪≫
    F.mapBiprod A A ≪≫ biprod.mapIso c c ≪≫ binaryBiprodToFin (O K)

def originalBinaryTwistedDoubleCohomologyEquiv (d : ℕ) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Cohomology (T K (L K (-2) ⊞ L K (-2)) (L K 2)) d ≃ₗ[K]
      (Fin 2 → Cohomology (O K) d) := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  exact (cohomologyBaseLinearEquivOfIso K (originalBinaryTwistedDoubleToFin K) d).trans
    (nativeCohomologyBiproductWarmEquiv K (fun _ : Fin 2 => O K) d)

end
end EPIPaperI.OriginalBinaryTwistedDoubleCohomology
