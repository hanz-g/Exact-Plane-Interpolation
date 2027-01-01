import EPIPaperISexticOriginalCobleOldExceptionalLocalDualEvaluation
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! Give the actual local Hom its structure-ring scalar action by genuine
postcomposition, and promote the verified same-frame evaluation to a
linear equivalence. This is local, not an assertion of a glued dual. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe u

/-- The scalar action on a native morphism is composition on its target. -/
@[instance_reducible]
def nativeHomGlobalSectionsModule {X : Scheme.{u}} (A B : X.Modules) :
    Module Γ(X,⊤) (A ⟶ B) :=
  Module.compHom (A ⟶ B) B.globalSectionsAction

variable {X : Scheme.{u}} (U : X.Opens) (A : X.Modules)
private abbrev O : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf

/-- Upgrade the already checked evaluation against the same frame.
The source module uses the actual scalar action defined above. -/
def localHomLinearEquiv (e : O U ≅ A.restrict U.ι) (B : U.toScheme.Modules) :
    letI : Module Γ(U.toScheme,⊤) (A.restrict U.ι ⟶ B) :=
      nativeHomGlobalSectionsModule (A.restrict U.ι) B
    (A.restrict U.ι ⟶ B) ≃ₗ[Γ(U.toScheme,⊤)] Γ(B,⊤) := by
  letI : Module Γ(U.toScheme,⊤) (A.restrict U.ι ⟶ B) :=
    nativeHomGlobalSectionsModule (A.restrict U.ι) B
  exact
    { toEquiv := localHomEquiv U A e B
      map_add' := fun φ ψ => by
        change localHomEquiv U A e B (φ + ψ) =
          localHomEquiv U A e B φ + localHomEquiv U A e B ψ
        simp only [localHomEquiv_apply, Scheme.Modules.Hom.add_app, AddCommGrpCat.hom_add_apply]
      map_smul' := fun r φ => by
        change localHomEquiv U A e B (φ ≫ B.globalSectionsSmul r) =
          r • localHomEquiv U A e B φ
        simp only [localHomEquiv_apply, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
          Scheme.Modules.globalSectionsSmul_app_top_apply] }

/-- The inverse actual frame still evaluates to one after supplying the
genuine structure-sheaf scalar action. -/
theorem localHomLinearEquiv_inverse_frame (e : O U ≅ A.restrict U.ι) :
    localHomLinearEquiv U A e (O U) e.inv = (1 : Γ(U.toScheme,⊤)) :=
  localHomEquiv_inv_frame U A e

end EPI.ActualOpenDualFrame

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- One actual old open at each original point works for every power,
and evaluation of the genuine dual local morphisms is now O-linear. -/
theorem originalCobleOld_exceptionalPower_local_linear_dual (x : OriginalCobleGluedOldArm K) :
    ∃ U : (OriginalCobleGluedOldArm K).Opens, x ∈ U ∧
      ∀ t : ℕ,
        let A := ((originalCobleOldExceptionalIdeal K)^t).sheaf.restrict U.ι
        let O : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf
        letI : Module Γ(U.toScheme,⊤) (A ⟶ O) :=
          EPI.ActualOpenDualFrame.nativeHomGlobalSectionsModule A O
        ∃ e : O ≅ A, ∃ q : (A ⟶ O) ≃ₗ[Γ(U.toScheme,⊤)] Γ(O,⊤),
          q e.inv = (1 : Γ(U.toScheme,⊤)) := by
  obtain ⟨U,hU,_,hJ⟩ := originalCobleOld_ideal_modules_locally_trivial_together K x
  refine ⟨U,hU,fun t => ?_⟩
  obtain ⟨e⟩ := hJ t
  exact ⟨e,EPI.ActualOpenDualFrame.localHomLinearEquiv U ((originalCobleOldExceptionalIdeal K)^t).sheaf e _,
    EPI.ActualOpenDualFrame.localHomLinearEquiv_inverse_frame U ((originalCobleOldExceptionalIdeal K)^t).sheaf e⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
