import EPIPaperIOriginalBinaryNormalQuadraticBoundarySigned
import EPIPaperIOriginalBinaryQuadraticObstructionHyperplane

/-! Paper I, Lemma 2.4: native multiplication by ANY homogeneous
quadratic is bilinear over the original coefficient field. This is
the pairing behind the two tangent directions of the pencil. It is
the existing signed native map, not an unrelated coordinate pairing.
No hypothesis about geometric extension classes is required. -/
namespace EPIPaperI.OriginalBinarySignedQuadraticCohomologyPairing
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticObstructionHyperplane
  (actualOriginalBinaryHomogeneousGroundSections)
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private abbrev form (K : Type u) [Field K] (F : G K 2) : Γ(L K 2,⊤) :=
  Proj.toTwistingSheaf (G K) rfl ⊤ F

private def m (K : Type u) [Field K] (F : G K 2) : L K (-4) ⟶ L K (-2) :=
  signedHomogeneousShift (G K) F.val F.property (-4)

private theorem m_apply (K : Type u) [Field K] (F : G K 2)
    (U : (J K).Opens) (t : Γ(L K (-4),U)) :
    (m K F).app U t =
      Proj.twistingSheaf.mul (G K) U (-4) 2 t
        ((L K 2).presheaf.map U.leTop.op (form K F)) := rfl

private theorem m_add (K : Type u) [Field K] (F F' : G K 2) :
    m K (F + F') = m K F + m K F' := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro t
  apply Proj.twistingSheaf.ext
  intro x
  change t.val x * (form K (F + F')).val ⟨x.val,trivial⟩ =
      t.val x * (form K F).val ⟨x.val,trivial⟩ +
        t.val x * (form K F').val ⟨x.val,trivial⟩
  have h : form K (F + F') = form K F + form K F' :=
    map_add (Proj.toTwistingSheaf (G K) (rfl : (2 : ℤ) = (2 : ℕ)) ⊤) F F'
  rw [h]
  exact mul_add _ _ _

private theorem m_smul (K : Type u) [Field K]
    [o : (J K).Over (Spec (CommRingCat.of K))]
    (c : K) (F : G K 2)
    (hF : form K (c • F) = baseRingToGlobalSections K (J K) c • form K F) :
    m K (c • F) =
      m K F ≫ (L K (-2)).globalSectionsSmul (baseRingToGlobalSections K (J K) c) := by
  let a := baseRingToGlobalSections K (J K) c
  change m K (c • F) = m K F ≫ (L K (-2)).globalSectionsSmul a
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro t
  apply Proj.twistingSheaf.ext
  intro x
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.smul_apply,
    m_apply, m_apply, hF, Proj.twistingSheaf.smul_apply,
    Proj.twistingSheaf.mul_apply, Proj.twistingSheaf.mul_apply,
    Proj.twistingSheaf.res_apply, Proj.twistingSheaf.res_apply]
  change t.val x * ((a.val ⟨x.val,trivial⟩).val * (form K F).val ⟨x.val,trivial⟩) =
    (a.val ⟨x.val,trivial⟩).val * (t.val x * (form K F).val ⟨x.val,trivial⟩)
  ring

def originalBinarySignedQuadraticCohomologyPairing (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    G K 2 →ₗ[K] (Cohomology (L K (-4)) 1 →ₗ[K] Cohomology (L K (-2)) 1) := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  refine { toFun := fun F => cohomologyMapBaseLinear K X (m K F) 1
           map_add' := ?_, map_smul' := ?_ }
  · intro F F'
    rw [m_add, cohomologyMapBaseLinear_add]
  · intro c F
    have hs : form K (c • F) = c • form K F :=
      (actualOriginalBinaryHomogeneousGroundSections K 2).map_smul c F
    have hF : form K (c • F) = baseRingToGlobalSections K X c • form K F :=
      hs.trans (base_smul_globalSections K X (L K 2) c (form K F))
    apply LinearMap.ext
    intro z
    rw [m_smul K c F hF, cohomologyMapBaseLinear_comp, LinearMap.comp_apply,
      RingHom.id_apply, LinearMap.smul_apply, base_smul_cohomology,
      cohomology_smul, cohomologyMapBaseLinear_apply]

theorem original_binary_signed_quadratic_cohomology_pairing_apply (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    ∀ (F : G K 2) (z : Cohomology (L K (-4)) 1),
      originalBinarySignedQuadraticCohomologyPairing K F z =
        cohomologyMapBaseLinear K X (signedHomogeneousShift (G K) F.val F.property (-4)) 1 z := by
  intro X overX F z
  rfl

end
end EPIPaperI.OriginalBinarySignedQuadraticCohomologyPairing
