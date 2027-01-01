import BiranIINativeHirzebruchSmoothRuling
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The projectivization of a genuine fixed-rank-one bundle is its
base. The single standard open of its affine symmetric algebra is
the whole Proj; its ring is the polynomial ring in no variables.
Apply the actual relative-Proj coefficient comparison on a basis of
affine opens of the native bundle. This supplies the true scheme
section for the prescribed split Hirzebruch quotient, not an
assumed section or a replacement projective model. -/
namespace BiranII.NativeProjectiveRankOneIso
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeProjectiveBundleAffineChart
open HomogeneousLocalization
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_symmetric_rank_one_proj_iso
    (R M : Type u) [CommRing R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis (Fin 1) R M) :
    IsIso (TauCeti.SymmetricAlgebra.projToSpec R M) := by
  let k : Fin 1 := default
  let G := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
  let a := _root_.SymmetricAlgebra.ι R M (b k)
  have ha : a ∈ G 1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (b k)
  have hTop : Proj.basicOpen G a = ⊤ := by
    have h := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M b b.span_eq
    simpa only [iSup_unique] using h
  let j := Proj.awayι G a ha one_pos
  let _ : IsIso j := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    ((Proj.opensRange_awayι G a ha one_pos).trans hTop)
  let _ : IsEmpty {i : Fin 1 // i ≠ k} := ⟨fun i => i.2 (Subsingleton.elim _ _)⟩
  let E : Away G a ≃ₐ[R] R :=
    (b.symmetricAlgebraAwayEquiv k).trans (MvPolynomial.isEmptyAlgEquiv R _)
  have hE : ⇑E.symm = algebraMap R (Away G a) := by
    funext r
    simpa only [Algebra.algebraMap_self_apply] using E.symm.commutes r
  have hRing : Function.Bijective (algebraMap R (Away G a)) := by
    rw [← hE]
    exact E.symm.bijective
  let _ : IsIso (CommRingCat.ofHom (algebraMap R (Away G a))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hRing
  have hComp : IsIso (j ≫ TauCeti.SymmetricAlgebra.projToSpec R M) := by
    change IsIso (Proj.awayι G a ha one_pos ≫ TauCeti.SymmetricAlgebra.projToSpec R M)
    rw [TauCeti.SymmetricAlgebra.awayι_projToSpec R M ha one_pos]
    change IsIso (Spec.map (CommRingCat.ofHom (algebraMap R (Away G a))))
    infer_instance
  let _ : IsIso (j ≫ TauCeti.SymmetricAlgebra.projToSpec R M) := hComp
  exact IsIso.of_isIso_comp_left j _

theorem actual_native_projective_rank_one_projection_iso
    {P : Scheme.{u}} (E : FiniteLocallyFreeSheaf.FixedRank P 1) :
    IsIso (projectiveBundle.projection P (nativeFixedRankQuasicoherent E).obj) := by
  classical
  let F := nativeFixedRankQuasicoherent E
  let A := ((gradedSymmetricAlgebra P).obj F).obj
  let π := projectiveBundle.projection P F.obj
  change IsIso π
  rw [← MorphismProperty.isomorphisms.iff]
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme)
  intro x
  obtain ⟨ι,hfin,hCard,V,hx,t,ht⟩ := E.obj.exists_bijective_linearCombination x
  let _ : Fintype ι := hfin
  obtain ⟨U,hU,hxU,hUV⟩ := exists_isAffineOpen_mem_and_subset hx
  let w : U ⟶ V := homOfLE hUV
  let q : (ι → Γ(P,U)) →ₗ[Γ(P,U)] Γ(E.obj.obj,U) :=
    Fintype.linearCombination Γ(P,U) (fun i => E.obj.obj.presheaf.map w.op (t i))
  let b₀ : Module.Basis ι Γ(P,U) ((Scheme.Modules.sectionsFunctor U).obj F.obj) :=
    Module.Basis.ofEquivFun (LinearEquiv.ofBijective q (ht U w)).symm
  let r : ι ≃ Fin 1 := Fintype.equivFinOfCardEq (hCard.trans (E.rank_apply x))
  let b := b₀.reindex r
  obtain ⟨e,hOver,_⟩ := actual_native_projective_bundle_affine_chart F U hU b
  let _ : IsIso (TauCeti.SymmetricAlgebra.projToSpec Γ(P,U)
      ((Scheme.Modules.sectionsFunctor U).obj F.obj)) :=
    actual_native_symmetric_rank_one_proj_iso Γ(P,U) _ b
  have hChart : IsIso (Proj.toSpecCoeff (A.gradedSectionsGrading U)) := by
    rw [← hOver]
    infer_instance
  refine ⟨U,hxU,?_⟩
  change IsIso (A.relativeProjToBase ∣_ U)
  exact (A.relativeProjToBase_morphismRestrict_iff
    (MorphismProperty.isomorphisms Scheme) hU).mpr hChart

end
end BiranII.NativeProjectiveRankOneIso
