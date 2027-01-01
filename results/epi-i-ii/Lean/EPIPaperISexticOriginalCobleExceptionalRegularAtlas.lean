import EPIPaperISexticOriginalCobleOldActualAffineCover
import EPIPaperISexticOriginalCobleExceptionalOnEveryOldReesChart
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import Mathlib.Algebra.Regular.SMul

/-! The actual old exceptional ideal has regular principal equations on all
of the original glued scheme. This is the local equation side of the public
effective Cartier criterion, without importing its large optional subtree. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private theorem oldExceptional_comap_puncture_eq_one {R : CommRingCat.{u}}
    (f : Spec R ⟶ OriginalCobleGluedOldArm K)
    (hf : Set.range f ⊆ originalCobleOldDensePuncture K) :
    (originalCobleOldExceptionalIdeal K).comap f =
      ofIdealTop (Ideal.span ({1} : Set Γ(Spec R, ⊤))) := by
  let J := originalCobleOldExceptionalIdeal K
  have h : f ⁻¹ᵁ J.support.compl = ⊤ := by
    rw [originalCobleOldExceptional_complement K]
    apply le_antisymm le_top
    intro y _
    exact (Scheme.Hom.mem_preimage f).mpr (hf ⟨y, rfl⟩)
  calc
    J.comap f = ⊤ := (comap_eq_top_iff J f).mpr h
    _ = _ := by
      rw [Ideal.span_singleton_one]
      ext U : 2
      simp [Ideal.map_top]

private theorem oldExceptional_regular_on_globalSections
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    IsSMulRegular Γ(Spec (CommRingCat.of (actualReesChart (OriginalCobleOldCoordinateCenter K) t)), ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of (actualReesChart
        (OriginalCobleOldCoordinateCenter K) t))).inv
          (originalCobleOldReesExceptionalRadius K t)) := by
  let B := CommRingCat.of (actualReesChart (OriginalCobleOldCoordinateCenter K) t)
  let e := (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv
  let r : B := originalCobleOldReesExceptionalRadius K t
  change IsSMulRegular Γ(Spec B, ⊤) (e.symm r)
  intro a b hab
  change e.symm r * a = e.symm r * b at hab
  apply e.injective
  apply originalCobleOldReesExceptionalRadius_regular K t
  simpa only [map_mul, e.apply_symm_apply] using congrArg e hab

theorem originalCobleOldExceptional_has_regular_principal_equations
    (x : OriginalCobleGluedOldArm K) :
    ∃ (Y : Scheme.{u}) (_ : IsAffine Y) (f : Y ⟶ OriginalCobleGluedOldArm K)
      (_ : IsOpenImmersion f), x ∈ Set.range f ∧
      ∃ a : Γ(Y, ⊤), IsSMulRegular Γ(Y, ⊤) a ∧
        (originalCobleOldExceptionalIdeal K).comap f = ofIdealTop (Ideal.span {a}) := by
  rcases originalCobleOld_mem_puncture_or_realReesChart K x with hx | ⟨t, hx⟩
  · obtain ⟨R, f, hf, hxR, hR⟩ := Scheme.exists_affine_mem_range_and_range_subset hx
    refine ⟨Spec R, inferInstance, f, hf, hxR, 1, IsSMulRegular.one _, ?_⟩
    exact oldExceptional_comap_puncture_eq_one K f hR
  · let J := OriginalCobleOldCoordinateCenter K
    let B := CommRingCat.of (actualReesChart J t)
    let f : Spec B ⟶ OriginalCobleGluedOldArm K := originalCobleOldReesAffineToGlued K t
    let a : Γ(Spec B, ⊤) := (Scheme.ΓSpecIso B).inv (originalCobleOldReesExceptionalRadius K t)
    let _ : IsOpenImmersion (originalCobleOldReesAffineToLeft K t) :=
      inferInstanceAs (IsOpenImmersion (Proj.awayι (ReesG J) (actualReesMonomial J t)
        (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.zero_lt_one))
    let _ : IsOpenImmersion (originalCobleOldLeftEmbedding K) :=
      originalCobleOldLeftEmbedding_isOpenImmersion K
    have hf : IsOpenImmersion f := IsOpenImmersion.comp
      (originalCobleOldReesAffineToLeft K t) (originalCobleOldLeftEmbedding K)
    refine ⟨Spec B, inferInstance, f, hf, hx, a, oldExceptional_regular_on_globalSections K t, ?_⟩
    exact originalCobleOldExceptionalIdeal_on_every_actualReesChart K t

end EPIPaperISexticProj.E0AlgebraicSpecialization
