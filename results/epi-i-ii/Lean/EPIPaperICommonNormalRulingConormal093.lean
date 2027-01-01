import EPIPaperICommonNormalDiskPencil093
import EPIPaperICommonApplicationNativeBinaryChart
import EPIPaperIOriginalBinaryTwistedNormalRow

/-! Paper I, Section 2. Obtain the actual conormal as two positive binary lines. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}

section
/-! On the binary line, cancel the twist by minus four in a balanced pair. -/
variable (K)

abbrev BinaryProj := EPIPaperI.OriginalBinaryHomTwistedSections.J K

abbrev binaryLine (n : ℤ) : InvertibleSheaf (BinaryProj K) :=
  TwoWeights.Applications.oldTwist K n

def cancelPair (F : X.Modules ≌ Y.Modules)
    (M N : X.Modules) (A : Y.Modules) (s : F.functor.obj M ≅ A ⊞ A)
    (e : F.functor.obj N ≅ A) : M ≅ N ⊞ N := by
  let : PreservesBinaryBiproducts F.functor := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact F.functor.preimageIso (X:=M) (Y:=N ⊞ N)
    (s ≪≫ (biprod.mapIso e e).symm ≪≫ (F.functor.mapBiprod N N).symm)

def minusFourEquiv : (BinaryProj K).Modules ≌ (BinaryProj K).Modules :=
  (binaryLine K (-4)).tensorRightDualEquivalence.symm

def cancelFour (M : (BinaryProj K).Modules) (s : M ⊗ L K (-4) ≅ Balanced K) :
    M ≅ L K 2 ⊞ L K 2 := by
  exact cancelPair (minusFourEquiv K) M (L K 2) (L K (-2)) s
    ((β_ (L K 2) (L K (-4))) ≪≫ monoidalToNamed K _ _ ≪≫
      EPIPaperI.OriginalBinaryTwistedNormalRow.originalBinaryMinusFourPlusTwoPair K)
end

section
/-! The conormal in the total space has two positive summands. -/
variable (D : InvertibleSheaf Y) (e : EPIPaperI.OriginalBinaryHomTwistedSections.J K ≅ Y)
    (l : L K (-4) ≅ (Scheme.Modules.pullback e.hom).obj D.obj.dual)

/-- Recover the conormal itself, with the positive sign. -/
def balanced_positive (M : Y.Modules) (s : (fromConormal D e).functor.obj M ≅ Balanced K) :
    (Scheme.Modules.pullback e.hom).obj M ≅ L K 2 ⊞ L K 2 := by
  let F := Scheme.Modules.pullback e.hom
  exact cancelFour K (F.obj M) ((Iso.refl _ ⊗ᵢ l) ≪≫
    Functor.Monoidal.μIso F M D.obj.dual ≪≫ s)
end

end
end EPI.Incidence.Coble.NormalPencil
