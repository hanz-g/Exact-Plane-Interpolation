import EPIPaperICommonNormalProductCriterion093
import EPIPaperICommonNormalRulingRestrictions093
import EPIPaperIEulerTwoLines

/-! Paper I, Section 2. The projective target of the ruling and its relative product criterion. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass projectiveLine)
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X Y T S : Scheme.{u}}

section
/-! Identify the classifying projective line with the standard projective line over the field. -/
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K)

def liftedBasis : Module.Basis (ULift.{u} (Fin 2)) K (Fin 2 → K) :=
  (Pi.basisFun K (Fin 2)).reindex Equiv.ulift.symm

def toFibre : CurveEuler.Sym K →+*ᵍ fibreGrade K :=
  GradedRingHom.mk (SymmetricAlgebra.equivMvPolynomial (liftedBasis K)).toRingHom (by
    intro i x h
    unfold fibreGrade
    rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial K _ (liftedBasis K)]
    exact ⟨x,h,rfl⟩)

def ofFibre : fibreGrade K →+*ᵍ CurveEuler.Sym K :=
  GradedRingHom.mk (SymmetricAlgebra.equivMvPolynomial (liftedBasis K)).symm.toRingHom
    (fun h => SymmetricAlgebra.equivMvPolynomial_symm_mem_homogeneousSubmodule _ h)

def fibreComparison : fibreLine K ≅ projectiveLine K :=
  let e := SymmetricAlgebra.equivMvPolynomial (liftedBasis K)
  Proj.mapIso (toFibre K) (ofFibre K) e.apply_symm_apply e.symm_apply_apply

theorem fibre_comparison_ground :
    (fibreComparison K).hom ≫ (projectiveLine K ↘ Spec (.of K)) = fibreBase K := by
  dsimp only [fibreComparison]
  erw [Proj.mapIso_hom,Proj.over_eq_toSpecCoeff_homogeneousSubmodule]
  apply Proj.map_toSpecCoeff
  intro r
  exact Subtype.ext ((SymmetricAlgebra.equivMvPolynomial (liftedBasis K)).commutes r)
end

section
/-! All integral twists match under the comparison, and the target is proper. -/
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K)

theorem fibre_comparison_class (n : ℤ) :
    LineBundleClass.pullback (fibreComparison K).hom (projectiveLine.twistingSheafClass K n) =
      mk (fibreTwist K n) := by
  let y := SymmetricAlgebra.equivMvPolynomial (liftedBasis K)
  have h : Function.Surjective (toFibre K) := y.surjective
  rw [projectiveLine.twistingSheafClass_eq_mk,LineBundleClass.pullback_mk,mk_eq_mk_iff]
  exact ⟨Proj.pullbackTwistingSheafIso (toFibre K)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective (toFibre K) h)
    (SymmetricAlgebra.ι K (Fin 2 → K))
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin 2 → K))
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K (Fin 2 → K) id (by simp)) n⟩

theorem fibre_proper : IsProper (fibreBase K) := by
  rw [← fibre_comparison_ground]
  infer_instance
end

section
/-! Field fibres of the actual classifying target are polarized projective lines. -/
variable {p : X ⟶ S} {q : Y ⟶ S} (e : X ≅ Y) (w : e.hom ≫ q = p)
    {L : LineBundleClass Y} {r : Spec (.of K) ⟶ S}

include w in
theorem polar_iso (a : PolarLine q L r) : PolarLine p (LineBundleClass.pullback e.hom L) r := by
  obtain ⟨i,h,u⟩ := a
  refine ⟨i ≫ e.inv,h.of_iso' (Iso.refl _) e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_,?_⟩
  · simp
  · simp
  · simpa using w
  · simp
  · rw [LineBundleClass.pullback_comp,Category.assoc,e.inv_hom_id,Category.comp_id,u]

theorem polar_target {k : Type u} [Field k] (t : Spec (.of k) ⟶ Spec (.of K)) :
    PolarLine (fibreBase K) (mk (fibreTwist K 1)) t := by
  rw [← fibre_comparison_class]
  exact polar_iso (fibreComparison K) (fibre_comparison_ground K) (polar_standard t)
end

section
/-! Two projections give the product when the exceptional ideal has degree one on every geometric line. -/
variable (p : X ⟶ S) (z : X ⟶ fibreLine K) (s : S ⟶ Spec (.of K))
    [IsLocallyNoetherian S] [IsProper p] [Flat p]

/-- Only the fibrewise degree of the exceptional ideal matters for
the product assertion. There is no compatibility of local coordinates
to check on overlaps. -/
theorem product_by_degree (w : z ≫ fibreBase K = p ≫ s)
    (M : LineBundleClass X) (L : LineBundleClass S)
    (h : M = LineBundleClass.pullback p L * LineBundleClass.pullback z (mk (fibreTwist K 1)))
    (a : ∀ x : S, PolarLine p M (S.fromSpecResidueField x)) :
    IsPullback p z s (fibreBase K) := by
  have := fibre_proper K
  exact ruling_cartesian p z s _ w.symm (mk (fibreTwist K 1))
    (fun x => (a x).untwist h) (fun _ => polar_target _)
end

end
end EPI.Incidence.Coble.NormalPencil
