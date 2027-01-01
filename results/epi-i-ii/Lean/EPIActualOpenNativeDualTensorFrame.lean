import EPIActualOpenNativeUnitSectionOne
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! The value of the genuine tensor-to-local-linear-Hom comparison is
an isomorphism on an actual open on which its first Hom argument is a
line bundle with the given true native frame. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct

namespace EPI.ActualOpenDualFrame
universe u
variable {X : Scheme.{u}} (A B : X.Modules) (U : X.Opens)

private abbrev O : X.Modules := SheafOfModules.unit X.ringCatSheaf

private def precomposeActualFrame
    (e : (O (X := X)).restrict U.ι ≅ A.restrict U.ι) :
    letI : Module Γ(X,U) (nativeOpenHomSections A B U) := nativeOpenHomSectionsModule A B U
    letI : Module Γ(X,U) (nativeOpenHomSections (O (X := X)) B U) :=
      nativeOpenHomSectionsModule (O (X := X)) B U
    nativeOpenHomSections A B U ≃ₗ[Γ(X,U)] nativeOpenHomSections (O (X := X)) B U := by
  letI : Module Γ(X,U) (nativeOpenHomSections A B U) := nativeOpenHomSectionsModule A B U
  letI : Module Γ(X,U) (nativeOpenHomSections (O (X := X)) B U) :=
    nativeOpenHomSectionsModule (O (X := X)) B U
  exact
    { toFun := fun φ => e.hom ≫ φ
      invFun := fun φ => e.inv ≫ φ
      left_inv := e.inv_hom_id_assoc
      right_inv := e.hom_inv_id_assoc
      map_add' := fun φ ψ => Preadditive.comp_add _ _ _ _ φ ψ
      map_smul' := fun _ _ => (Category.assoc _ _ _).symm }

/-- The actual local pure tensor pairing is bijective on the same open
of the native scheme, with no assumption about a different model. -/
theorem nativeOpenDualTensorEvaluation_bijective
    (frame : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ A.restrict U.ι) :
    Function.Bijective (nativeOpenDualTensorEvaluation A B U) := by
  let OX : X.Modules := O
  let _ : Module Γ(X,U) (nativeOpenHomSections A OX U) := nativeOpenHomSectionsModule A OX U
  let _ : Module Γ(X,U) (nativeOpenHomSections A B U) := nativeOpenHomSectionsModule A B U
  let _ : Module Γ(X,U) (nativeOpenHomSections OX OX U) := nativeOpenHomSectionsModule OX OX U
  let _ : Module Γ(X,U) (nativeOpenHomSections OX B U) := nativeOpenHomSectionsModule OX B U
  let e := restrictUnitIso U.ι ≪≫ frame
  let p := precomposeActualFrame A B U e
  let p₀ := precomposeActualFrame A OX U e
  let u := nativeOpenUnitSectionLinearEquiv B U
  let u₀ := nativeOpenUnitSectionLinearEquiv OX U
  let d : nativeOpenHomSections A OX U ≃ₗ[Γ(X,U)] Γ(X,U) := p₀.trans u₀.symm
  let L := TensorProduct.congr (LinearEquiv.refl Γ(X,U) Γ(B,U)) d
  let R := TensorProduct.rid Γ(X,U) Γ(B,U)
  let F := L.trans (R.trans (u.trans p.symm))
  have hF : nativeOpenDualTensorEvaluation A B U = F.toLinearMap := by
    apply TensorProduct.ext'
    intro b ξ
    apply p.injective
    change p (nativeOpenDualTensorEvaluation A B U (b ⊗ₜ[Γ(X,U)] ξ)) =
      p (p.symm (u (R (L (b ⊗ₜ[Γ(X,U)] ξ)))))
    rw [LinearEquiv.apply_symm_apply]
    change p (nativeOpenDualTensorEvaluation A B U (b ⊗ₜ[Γ(X,U)] ξ)) =
      u (TensorProduct.rid Γ(X,U) Γ(B,U)
        (TensorProduct.congr (LinearEquiv.refl Γ(X,U) Γ(B,U)) d (b ⊗ₜ[Γ(X,U)] ξ)))
    rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.rid_tmul,
      nativeOpenDualTensorEvaluation_tmul]
    let r := d ξ
    let a : Γ(OX,U) := (1 : Γ(X,U))
    let r₀ : Γ(OX,U) := r
    have hr : r • a = r₀ := mul_one r
    have hd : e.hom ≫ ξ = r • 𝟙 (OX.restrict U.ι) := by
      calc
        e.hom ≫ ξ = u₀ r₀ := (u₀.apply_symm_apply (p₀ ξ)).symm
        _ = u₀ (r • a) := congrArg u₀ hr.symm
        _ = r • u₀ a := u₀.map_smul r a
        _ = r • 𝟙 (OX.restrict U.ι) :=
          congrArg (fun z : nativeOpenHomSections OX OX U => r • z)
            (nativeOpenUnitSectionLinearEquiv_one U)
    let σ₀ := (OX.restrict U.ι).globalSectionsSmul (U.topIso.inv r)
    let σ := (B.restrict U.ι).globalSectionsSmul (U.topIso.inv r)
    have hd' : e.hom ≫ ξ = 𝟙 (OX.restrict U.ι) ≫ σ₀ := hd
    change e.hom ≫ ξ ≫ u b = u (r • b)
    calc
      e.hom ≫ ξ ≫ u b = (e.hom ≫ ξ) ≫ u b := (Category.assoc _ _ _).symm
      _ = (𝟙 (OX.restrict U.ι) ≫ σ₀) ≫ u b := congrArg (fun z => z ≫ u b) hd'
      _ = u b ≫ σ := by
        rw [Category.id_comp]
        exact globalSectionsSmul_naturality (u b) (U.topIso.inv r)
      _ = u (r • b) := (u.map_smul r b).symm
  rw [hF]
  exact F.bijective

end EPI.ActualOpenDualFrame

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.ActualOpenDualFrame
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- On the actual old scheme every point has a genuine neighbourhood on
which the true exceptional dual tensor evaluation is bijective. -/
theorem originalCobleOld_dualTensorEvaluation_locally_bijective
    (B : (OriginalCobleGluedOldArm K).Modules) (x : OriginalCobleGluedOldArm K) :
    ∃ U : (OriginalCobleGluedOldArm K).Opens, x ∈ U ∧ ∀ t : ℕ,
      Function.Bijective
        (nativeOpenDualTensorEvaluation ((originalCobleOldExceptionalIdeal K)^t).sheaf B U) := by
  obtain ⟨U, hU, _, hJ⟩ := originalCobleOld_ideal_modules_locally_trivial_together K x
  refine ⟨U, hU, fun t => ?_⟩
  obtain ⟨e⟩ := hJ t
  exact nativeOpenDualTensorEvaluation_bijective _ B U e

end EPIPaperISexticProj.E0AlgebraicSpecialization
