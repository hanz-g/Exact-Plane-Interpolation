/-
The pointwise multiplication recipe is adapted from pinned Tau Ceti
ProjectiveSpectrum.TwistingSheaf.MulSection and Blowup.TwistingSheaf
(Apache-2.0), with only the existing native degrees one and zero.
-/
import BiranIIOriginalFirstNativeExceptionalInverseVariable

/-! A genuine morphism of the two existing native twisting sheaves.
Its actual generator coefficient on every labeled pivot is the same
coefficient-ring element used in the original exceptional ideal. -/
namespace BiranII.OriginalFirstNativeExceptionalTwistingMultiplication
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open BiranII.OriginalFirstNativeExceptionalInverseVariable
open scoped AlgebraicGeometry
open reesAlgebra
set_option autoImplicit false
noncomputable section
universe u w

variable {A : Type u} [CommRing A] (J : Ideal A)
variable {ι : Type w} (x : ι → A) (hx : ∀ i, x i ∈ J)
variable (hJ : Ideal.span (Set.range x) = J)

def firstNativeExceptionalTwistingMultiplication :
    Proj.twistingSheaf (grade J) 1 ⟶ Proj.twistingSheaf (grade J) 0 where
  val.app U := ModuleCat.ofHom (X := (Proj.twistingSheaf (grade J) 1).val.obj U)
    (Y := (Proj.twistingSheaf (grade J) 0).val.obj U)
    ((Proj.twistingSheaf.mul (grade J) U.unop 1 (-1)).flip
      ((Proj.twistingSheaf (grade J) (-1)).presheaf.map U.unop.leTop.op
        (firstNativeExceptionalInverseVariable J x hx hJ)))
  val.naturality _ := rfl

/-- The actual coefficient read back from the first Rees structure morphism. -/
def firstNativeExceptionalTwistingCoefficient (U : (Proj (grade J)).Opens) (a : A) :
    Γ(Proj (grade J), U) :=
  (Proj.toSpecCoeff (grade J)).appLE ⊤ U (le_top.trans (Scheme.Hom.preimage_top _).ge)
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)

theorem firstNativeExceptionalTwistingCoefficient_apply
    (U : (Proj (grade J)).Opens) (a : A) (z : U) :
    ((firstNativeExceptionalTwistingCoefficient J U a).val z).val =
      Localization.mk (gradeZeroEquiv J a : reesAlgebra J) 1 := by
  dsimp only [firstNativeExceptionalTwistingCoefficient, Scheme.Hom.appLE]
  rw [CommRingCat.comp_apply]
  exact (Proj.val_toSpecCoeff_appTop_apply (grade J) a ⟨z.val, trivial⟩).trans
    (congrArg (Localization.mk · 1)
      (by rw [gradeZeroEquiv_apply, SetLike.GradeZero.coe_algebraMap]))

theorem actual_first_native_exceptional_twisting_multiplication_app
    (U : (Proj (grade J)).Opens) (s : Γ(Proj.twistingSheaf (grade J) 1, U)) :
    (firstNativeExceptionalTwistingMultiplication J x hx hJ).app U s =
      Proj.twistingSheaf.mul (grade J) U 1 (-1) s
        ((Proj.twistingSheaf (grade J) (-1)).presheaf.map U.leTop.op
          (firstNativeExceptionalInverseVariable J x hx hJ)) := rfl

end
end BiranII.OriginalFirstNativeExceptionalTwistingMultiplication
