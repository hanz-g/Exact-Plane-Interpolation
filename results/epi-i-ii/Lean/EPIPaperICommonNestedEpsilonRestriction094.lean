import EPIPaperICommonNestedLiftTest094
import EPIPaperICommonNestedSectionBlocks094

/-! I 2.6. Detecting surjectivity of restriction by a nonzero epsilon multiple. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open EPI.ExtRow.Thickening
open EPI.Incidence.Coble.NormalPencil
open LineExtension
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Multiplication by the genuine parameter and ordinary restriction. -/
variable (j : X ⟶ Y) {ε : Γ(Y,⊤)}
  (T : Thickening ε (central j)) (hp : T.p = quotient j)
  (N : InvertibleSheaf Y)

include hp in
/-- The restriction of a global section vanishes exactly when the
dual parameter kills it. This uses the genuine short exact sequence
of the restriction and not a choice of local trivialization. -/
theorem restriction_zero (x : Γ(N.obj,⊤)) :
    j.pullbackSections N.obj ⊤ x = 0 ↔ ε • x = 0 := by
  have e := reduce_under j T hp N 0 x
  rw [unitHomEquivTop_zero] at e
  have u : under j N 0 = 0 := by
    unfold under lift_equation
    rw [Functor.map_zero,Limits.zero_comp,Limits.comp_zero]
  rw [u] at e
  refine e.symm.trans ?_
  have hi : Mono (T.overLine N).i := (T.overLine N).short.mono_f
  erw [← cancel_mono (T.overLine N).i,Limits.zero_comp,Category.assoc,← T.parameter_line]
  apply Iff.trans (N.obj.unitHomEquivTop.injective.eq_iff.symm)
  erw [unitHomEquivTop_zero,unitHomEquivTop_comp,globalSectionsSmul_app_top_apply,
    N.obj.unitHomEquivTop.apply_symm_apply]
end

section
/-! Paper I, Proposition 2.6. A nonzero epsilon multiple suffices. -/
variable (j : X ⟶ Y) {ε : Γ(Y,⊤)}
  (T : Thickening ε (central j)) (hp : T.p = quotient j)
  (N : InvertibleSheaf Y)
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  [Y.Over (Spec (.of K))] [j.IsOver (Spec (.of K))]

include hp in
/-- For a one-dimensional central space of sections, a nonzero
epsilon multiple is sufficient to lift every central section. -/
theorem restriction_onto {M : X.Modules} (e : M ≅ (pullback j).obj N.obj)
    (dim : Module.finrank K Γ(M,⊤) = 1) (x : Γ(N.obj,⊤)) (hx : ε • x ≠ 0) :
    ∀ y : Γ((pullback j).obj N.obj,⊤), ∃ z, j.pullbackSections N.obj ⊤ z = y := by
  have c : CommSq j (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
    constructor
    change j ≫ _ = _ ≫ Spec.map (𝟙 (.of K))
    rw [Spec.map_id,Category.comp_id,HomIsOver.comp_over]
  let P := (pullback j).obj N.obj
  let : Algebra K Γ(Y,⊤) :=
    ((Y.baseRingToStructurePresheaf K).app (Opposite.op ⊤)).hom.toAlgebra
  let : Algebra K Γ(X,j ⁻¹ᵁ ⊤) :=
    ((X.baseRingToStructurePresheaf K).app (Opposite.op (j ⁻¹ᵁ ⊤))).hom.toAlgebra
  have : IsScalarTower K Γ(Y,⊤) Γ(N.obj,⊤) :=
    .of_algebraMap_smul fun r x =>
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul K Y N.obj r x).symm
  let : Module K Γ(P,j ⁻¹ᵁ ⊤) := globalSectionsBaseModule K X P
  have : IsScalarTower K Γ(X,j ⁻¹ᵁ ⊤) Γ(P,j ⁻¹ᵁ ⊤) :=
    .of_algebraMap_smul fun r x =>
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul K X P r x).symm
  let f : Γ(N.obj,⊤) →ₗ[K] Γ((pullback j).obj N.obj,⊤) :=
    j.pullbackSectionsBaseLinear N.obj ⊤ c
  let b : Γ(M,⊤) ≃ₗ[Γ(X,⊤)] Γ(P,⊤) := ((sectionsFunctor ⊤).mapIso e).toLinearEquiv
  let g : Γ(M,⊤) ≃ₗ[K] Γ(P,⊤) :=
    { b.toAddEquiv with
      map_smul' := fun r x => by
        change b (r • x) = r • b x
        rw [base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
          base_smul_globalSections_eq_baseRingToStructurePresheaf_smul K X P, _root_.map_smul] }
  have ne : f x ≠ 0 := mt (restriction_zero j T hp N x).mp hx
  intro y
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_ne_zero' (f x) ne).mp
    (g.finrank_eq.symm.trans dim) y
  exact ⟨a • x,(_root_.map_smul f a x).trans ha⟩
end

end
end EPI.Incidence.NormalDirections.Nested
