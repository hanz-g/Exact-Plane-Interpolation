import EPIPaperISexticOriginalCobleOldActualCartierProduct
import EPIPaperISexticOriginalCobleOldPunctureRegularPrincipal

/-! At every point of the genuine original old surface, the actual strict
transform has a regular principal equation, and the total pullback of
the same sextic is the previously proved actual squared-exceptional product. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev D := originalCobleStrictTransformIdeal K

/-- Regular principal equations for the actual strict transform, at every
point of this same original glued old Coble surface. -/
theorem originalCobleOldStrictTransform_regular_principal_everywhere
    (x : Y K) :
    ∃ A : (Y K).affineOpens, x ∈ A.val ∧
      ∃ g : Γ(Y K,A.val), IsRegular g ∧ (D K).ideal A = Ideal.span (Set.singleton g) := by
  by_cases hx : x ∈ originalCobleOldPuncturedOpen K
  · exact originalCobleOldStrictTransform_regular_principal_at_puncture K x hx
  · obtain ⟨s,t,hData,hCover⟩ := originalCobleOld_glued_separator_atlas K
    have hxU :
        x ∈ originalCobleOldDensePuncture K ⊔
          (⨆ i : Fin 10, ⨆ j : Fin 2, (originalCobleOldSeparatorAffineOpen K (t i j) (s i)).val) :=
      hCover.ge (Opens.mem_top x)
    have hxP : x ∉ originalCobleOldDensePuncture K := hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ((Opens.mem_sup.mp hxU).resolve_left hxP)
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hi
    obtain ⟨hs,hKeep,_,hI,ht⟩ := hData i
    obtain ⟨_,_,_,_,_,g,_,_,hg,_,hD,_,_,_,_,_⟩ :=
      originalCobleOldSelectedMarked_local_Cartier K i j (t i j) (s i) hs (ht j) hI hKeep
    exact ⟨originalCobleOldSeparatorAffineOpen K (t i j) (s i),hj,g,hg,hD⟩

/-- The exact old strict-transform ideal has regular principal equations
on an affine cover, and the total pulled sextic ideal is its product with J². -/
theorem originalCobleOldStrictTransform_total_product_and_regular_atlas :
    (literalSexticOriginalQuotientToPlane K).ker.comap (originalCobleGluedOldProjection K) =
        (D K) * (originalCobleOldExceptionalIdeal K)^2 ∧
      ∃ (ι : Type u) (U : ι → (Y K).affineOpens),
        (⨆ i, (U i).val) = ⊤ ∧
        ∀ i, ∃ g : Γ(Y K,(U i).val), IsRegular g ∧
          (D K).ideal (U i) = Ideal.span (Set.singleton g) := by
  classical
  have hProduct := originalCobleOld_total_sextic_eq_exceptional_sq_strict K
  choose U hx hU using originalCobleOldStrictTransform_regular_principal_everywhere K
  refine ⟨hProduct.trans (mul_comm _ _), Y K,U,top_unique ?_,hU⟩
  intro x _
  exact Opens.mem_iSup.mpr ⟨x,hx x⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
