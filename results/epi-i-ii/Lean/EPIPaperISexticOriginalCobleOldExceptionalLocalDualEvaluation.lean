import EPIPaperISexticOriginalCobleOldIdealOpenLineFrames
import Mathlib.CategoryTheory.HomCongr

/-! Exact local dual evaluation on the same old Coble scheme.
No site internal-Hom, tensor, or named line-bundle library is imported.
The result is a statement about real sheaf morphisms on actual opens. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe u

variable {X : Scheme.{u}} (U : X.Opens) (A : X.Modules)

private abbrev O : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf

/-- On the true open, evaluate a morphism from A on the chosen genuine
frame, via the native scheme unit/H⁰ equivalence. -/
def localHomEquiv (e : O U ≅ A.restrict U.ι) (B : U.toScheme.Modules) :
    (A.restrict U.ι ⟶ B) ≃ Γ(B,⊤) :=
  (e.symm.homCongr (Iso.refl B)).trans B.unitHomEquivTop

theorem localHomEquiv_apply (e : O U ≅ A.restrict U.ι)
    {B : U.toScheme.Modules} (φ : A.restrict U.ι ⟶ B) :
    localHomEquiv U A e B φ =
      Scheme.Modules.Hom.app (X := U.toScheme) φ ⊤
        (Scheme.Modules.Hom.app (X := U.toScheme) e.hom ⊤ (1 : Γ(U.toScheme,⊤))) := by
  change B.unitHomEquivTop (e.hom ≫ φ ≫ 𝟙 B) = _
  have h : e.hom ≫ φ ≫ 𝟙 B = e.hom ≫ φ := by rw [Category.comp_id]
  exact (congrArg B.unitHomEquivTop h).trans rfl

/-- The inverse frame is the actual dual section, taking value one
against precisely the original frame. -/
theorem localHomEquiv_inv_frame (e : O U ≅ A.restrict U.ι) :
    localHomEquiv U A e (O U) e.inv = (1 : Γ(U.toScheme,⊤)) := by
  change (O U).unitHomEquivTop (e.hom ≫ e.inv ≫ 𝟙 (O U)) = _
  have h : e.hom ≫ e.inv ≫ 𝟙 (O U) = 𝟙 (O U) := by
    rw [Category.comp_id, e.hom_inv_id]
  exact (congrArg (O U).unitHomEquivTop h).trans rfl

/-- The exact dual transition is the inverse of the actual transition of
frames. This is an identity of real sheaf morphisms, not scalar notation. -/
theorem inverseFrame_transition (e₁ e₂ : O U ≅ A.restrict U.ι) :
    e₂.inv = e₁.inv ≫ (e₂ ≪≫ e₁.symm).inv := by
  change e₂.inv = e₁.inv ≫ e₁.hom ≫ e₂.inv
  rw [← Category.assoc, e₁.inv_hom_id, Category.id_comp]

end EPI.ActualOpenDualFrame

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev O (U : (Y K).Opens) : U.toScheme.Modules :=
  SheafOfModules.unit U.toScheme.ringCatSheaf

/-- For every old point and all actual exceptional powers on one common
open, the native Hom dual has its canonical local section of value one. -/
theorem originalCobleOld_exceptionalPower_local_dual_evaluation (x : Y K) :
    ∃ U : (Y K).Opens, x ∈ U ∧
      ∀ t : ℕ, ∃ e : O K U ≅ ((J K)^t).sheaf.restrict U.ι,
        ∃ q : (((J K)^t).sheaf.restrict U.ι ⟶ O K U) ≃ Γ(O K U,⊤),
          q e.inv = (1 : Γ(U.toScheme,⊤)) := by
  obtain ⟨U,hU,_,hJ⟩ := originalCobleOld_ideal_modules_locally_trivial_together K x
  refine ⟨U,hU,fun t => ?_⟩
  obtain ⟨e⟩ := hJ t
  exact ⟨e,EPI.ActualOpenDualFrame.localHomEquiv U ((J K)^t).sheaf e (O K U),
    EPI.ActualOpenDualFrame.localHomEquiv_inv_frame U ((J K)^t).sheaf e⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
