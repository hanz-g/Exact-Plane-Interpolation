import BiranIIReesCartierAffineAtlas
import BiranIIReesIdealSheafPowers
import BiranIIReesClosedIdealPowers
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! The module sheaf of the nth ideal power of the exceptional effective Cartier subscheme. Invertibility is a separate proposition. -/
namespace BiranII
open CategoryTheory AlgebraicGeometry Scheme.Modules
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

def reesExceptionalIdealPower (n : ℕ) : (Proj (ReesG I)).IdealSheafData :=
  (actualReesExtendedPower I 1) ^ n

/-- Standard negative twist as the actual ideal-sheaf module of the Cartier multiple. -/
def reesExceptionalIdealModule (n : ℕ) : (Proj (ReesG I)).Modules :=
  (reesExceptionalIdealPower I n).sheaf

abbrev reesExceptionalIdealSection (n : ℕ) := Γ(reesExceptionalIdealModule I n, ⊤)

instance reesExceptionalIdealSectionModule (n : ℕ) :
    Module A (reesExceptionalIdealSection I n) := by
  let a₀ : A →+* Γ(Proj (ReesG I), ⊤) := algebraMap A (reesProjGamma I)
  exact Module.compHom (reesExceptionalIdealSection I n) a₀

def reesExceptionalSectionsEquivClosedKernel (n : ℕ) :
    reesExceptionalIdealSection I n ≃ₗ[A] ↥((actualReesClosedGammaIdeal I n).restrictScalars A) := by
  let J := reesExceptionalIdealPower I n
  let L : Ideal (reesProjGamma I) := J.sections ⊤
  have he : L = actualReesClosedGammaIdeal I n := by
    change ((actualReesExtendedPower I 1) ^ n).sections ⊤ = _
    rw [← actualReesExtendedPower_eq_pow I n]
    rfl
  let e := J.sheafSectionsEquiv ⊤
  let eA : reesExceptionalIdealSection I n ≃ₗ[A] ↥(L.restrictScalars A) :=
    { toEquiv := e.toEquiv
      map_add' := fun x y => e.map_add x y
      map_smul' := fun r x => e.map_smul (algebraMap A (reesProjGamma I) r) x }
  exact eA.trans (LinearEquiv.ofEq (L.restrictScalars A)
    ((actualReesClosedGammaIdeal I n).restrictScalars A)
    (congrArg (fun T : Ideal (reesProjGamma I) => T.restrictScalars A) he))

variable [IsDomain A]
theorem reesExceptional_isEffectiveCartier :
    HasRegularPrincipalAtlas (actualReesExtendedPower I 1) :=
  actualReesExtendedPower_regularPrincipal I 1

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] [Algebra K A]
  [Algebra.FiniteType K A] [Algebra.IsStandardSmoothOfRelativeDimension 2 K A]
  (p : A →ₐ[K] K)

/-- Actual global O-module sections of the negative Cartier twist in the standard smooth chart. -/
def actualStandardSmoothExceptionalTwistSections (n : ℕ) :
    ↥(atPoint p ^ n) ≃ₗ[A] reesExceptionalIdealSection (atPoint p) n :=
  (actualStandardSmoothClosedIdealPowerEquiv p n).trans
    (reesExceptionalSectionsEquivClosedKernel (atPoint p) n).symm

end
end BiranII
