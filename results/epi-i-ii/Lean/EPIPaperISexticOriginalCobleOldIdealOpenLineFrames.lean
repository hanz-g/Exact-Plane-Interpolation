import EPIActualOpenModuleFrame
import EPIActualIdealRegularOpenFrame
import EPIPaperISexticOriginalCobleOldStrictTransformRegularAtlas
import EPIPaperISexticOriginalCobleExceptionalPowersAffineFrames

/-! The same actual old ideal sheaves, trivialized on a common genuine
open subscheme. This is local freeness with the original ideal
inclusions and their actual generating sections, not a new line object. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualIdealRegularFrame
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)
  (A : X.affineOpens) (a : Γ(X,A.val)) (ha : IsSMulRegular Γ(X,A.val) a)
  (hIa : I.ideal A = Ideal.span (Set.singleton a))

/-- The true regular ideal module is free of rank one on each actual
open subscheme contained in its affine generator chart. -/
def generatorOpenIso (U : X.Opens) (hU : U ≤ A.val) :
    (show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf) ≅
      I.sheaf.restrict U.ι := by
  let s := generatorSection I A a hIa
  let r : Γ(I.sheaf,U) := I.sheaf.presheaf.map (homOfLE hU).op s
  refine EPI.ActualOpenModuleFrame.frameIso I.sheaf U r fun V hV => ?_
  have he : I.sheaf.presheaf.map (homOfLE hV).op r =
      I.sheaf.presheaf.map (homOfLE (hV.trans hU)).op s := by
    change I.sheaf.presheaf.map (homOfLE hV).op
      (I.sheaf.presheaf.map (homOfLE hU).op s) =
        I.sheaf.presheaf.map (homOfLE (hV.trans hU)).op s
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  have hf : (fun x : Γ(X,V) => x • I.sheaf.presheaf.map (homOfLE hV).op r) =
      scalarMulFrame I A a hIa V (hV.trans hU) :=
    funext fun x => congrArg (x • ·) he
  exact (congrArg Function.Bijective hf).mpr
    (scalar_mul_generator_bijective_on_subopen I A a hIa ha V (hV.trans hU))

theorem generatorOpenIso_hom (U : X.Opens) (hU : U ≤ A.val) :
    (generatorOpenIso I A a ha hIa U hU).hom =
      EPI.ActualOpenModuleFrame.frameHom I.sheaf U
        (I.sheaf.presheaf.map (homOfLE hU).op (generatorSection I A a hIa)) :=
  rfl

end EPI.ActualIdealRegularFrame

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev J := originalCobleOldExceptionalIdeal K

/-- At every actual old-arm point, the actual Γ ideal and all powers of
the original exceptional ideal really restrict to the structure sheaf on
one common open bearing the same old point. -/
theorem originalCobleOld_ideal_modules_locally_trivial_together (x : Y K) :
    ∃ U : (Y K).Opens, x ∈ U ∧
      Nonempty ((show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf) ≅
        (D K).sheaf.restrict U.ι) ∧
      ∀ t : ℕ,
        Nonempty ((show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf) ≅
          ((J K)^t).sheaf.restrict U.ι) := by
  obtain ⟨A,hA,a,ha,hD⟩ := originalCobleOldStrictTransform_regular_principal_everywhere K x
  obtain ⟨B,hB,b,hJ⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K x
  let U := A.val ⊓ B.val
  have ha' : IsSMulRegular Γ(Y K,A.val) a := ha.left
  refine ⟨U,⟨hA,hB⟩,⟨?_⟩,fun t => ⟨?_⟩⟩
  · exact EPI.ActualIdealRegularFrame.generatorOpenIso (D K) A a ha' hD U inf_le_left
  · exact EPI.ActualIdealRegularFrame.generatorOpenIso ((J K)^t) B (b^t) (hJ t).1
      (hJ t).2 U inf_le_right

end EPIPaperISexticProj.E0AlgebraicSpecialization
