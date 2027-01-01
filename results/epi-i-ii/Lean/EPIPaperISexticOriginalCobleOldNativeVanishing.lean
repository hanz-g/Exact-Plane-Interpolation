import EPIPaperISexticOriginalCobleOffCenterProductVanish
import EPIPaperISexticOriginalCobleOldDenseRestriction

/-! Vanishing of the native original Hom on the exact old glued
model. Restriction of the section of the positive exceptional
source is normalized by the actual inclusion and the target is
detected on the true dense puncture. This does not assert an
additional global identification of an externally named line bundle. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private theorem exceptional_unit_restrict (t : ℕ) (A : (OriginalCobleGluedOldArm K).Opens)
    (hA : A ≤ originalCobleOldPuncturedOpen K) :
    (((originalCobleOldExceptionalIdeal K)^t).sheaf.presheaf.map (homOfLE hA).op)
      (originalCobleOldExceptionalPower_unitFrame K t (originalCobleOldPuncturedOpen K) le_rfl) =
    originalCobleOldExceptionalPower_unitFrame K t A hA := by
  let Y := OriginalCobleGluedOldArm K
  let J := (originalCobleOldExceptionalIdeal K)^t
  let P := originalCobleOldPuncturedOpen K
  let e : A ⟶ P := homOfLE hA
  let w := originalCobleOldExceptionalPower_unitFrame K t P le_rfl
  let wA := originalCobleOldExceptionalPower_unitFrame K t A hA
  apply J.sheafι_app_injective A
  have h : J.sheafι.app A (J.sheaf.presheaf.map e.op w) =
     (Y.presheaf.map e.op).hom (J.sheafι.app P w) :=
    J.sheafι.mapPresheaf.naturality_apply e.op w
  exact h.trans ((congrArg (Y.presheaf.map e.op).hom
    (originalCobleOldExceptionalPower_unitFrame_read K t P le_rfl)).trans
      ((map_one (Y.presheaf.map e.op).hom).trans
        (originalCobleOldExceptionalPower_unitFrame_read K t A hA).symm))

private theorem originalCobleOldVanishingHom_app_off_center_zero (d : ℕ) (hd : d < 6) (t : ℕ)
    (f : OriginalCobleOldVanishingHom K (d : ℤ) t) (A : (OriginalCobleGluedOldArm K).Opens)
    (hA : A ≤ originalCobleOldPuncturedOpen K)
    (s : Γ(((originalCobleOldExceptionalIdeal K)^t).sheaf,A)) : f.app A s = 0 := by
  let J := (originalCobleOldExceptionalIdeal K)^t
  let N := OriginalCobleStrictTransformTwist K (d : ℤ)
  let P := originalCobleOldPuncturedOpen K
  let w := originalCobleOldExceptionalPower_unitFrame K t P le_rfl
  let wA := originalCobleOldExceptionalPower_unitFrame K t A hA
  let e : A ⟶ P := homOfLE hA
  have hNat : f.app A (J.sheaf.presheaf.map e.op w) =
      N.presheaf.map e.op (f.app P w) := f.mapPresheaf.naturality_apply e.op w
  have hP : f.app P w = 0 := originalCobleOldStrictTransformTwist_offCenter_zero K d hd (f.app P w)
  have hWA : f.app A wA = 0 :=
    (congrArg (f.app A).hom (exceptional_unit_restrict K t A hA)).symm.trans
      (hNat.trans ((congrArg (N.presheaf.map e.op).hom hP).trans
        (map_zero (N.presheaf.map e.op).hom)))
  let a : Γ(OriginalCobleGluedOldArm K, A) :=
    originalCobleOldVanishingHom_scalar K t A s
  have hFormula : f.app A s = a • f.app A wA :=
    originalCobleOldVanishingHom_app_eq_smul K (d : ℤ) t f A hA s
  exact hFormula.trans ((congrArg (fun x : Γ(N,A) => a • x) hWA).trans
    (smul_zero a))

/-- All original positive-exceptional Hom sections are zero for d<6,
with the actual source ideal power, actual strict transform, and actual
glued π. The original 0≤varpi≤5 is exactly in this range. -/
theorem originalCobleOldVanishingHom_eq_zero (d : ℕ) (hd : d < 6) (t : ℕ)
    (f : OriginalCobleOldVanishingHom K (d : ℤ) t) : f = 0 := by
  let Y := OriginalCobleGluedOldArm K
  let J := (originalCobleOldExceptionalIdeal K)^t
  let C := originalCobleStrictTransformIdeal K
  let M := originalCobleOldPulledPlaneTwist K (d : ℤ)
  let N := OriginalCobleStrictTransformTwist K (d : ℤ)
  let j : N ⟶ M := inclusion C M
  let g := f ≫ j
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext _ _
  intro s
  let V : Y.Opens := U.unop
  let A := V ⊓ originalCobleOldDensePuncture K
  let e : A ⟶ V := homOfLE inf_le_left
  change f.app V s = 0
  apply inclusion_app_injective C M V
  change g.app V s = j.app V 0
  have hz : g.app V s = 0 := by
    apply originalCobleOldPulledTwist_restrict_puncture_injective K d V
    have hNat : g.app A (J.sheaf.presheaf.map e.op s) =
        M.presheaf.map e.op (g.app V s) := g.mapPresheaf.naturality_apply e.op s
    have hA : f.app A (J.sheaf.presheaf.map e.op s) = 0 :=
      originalCobleOldVanishingHom_app_off_center_zero K d hd t f A inf_le_right _
    have hG : g.app A (J.sheaf.presheaf.map e.op s) = 0 :=
      (congrArg (j.app A).hom hA).trans (map_zero (j.app A).hom)
    exact hNat.symm.trans (hG.trans (map_zero (M.presheaf.map e.op).hom).symm)
  exact hz.trans (map_zero (j.app V).hom).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
