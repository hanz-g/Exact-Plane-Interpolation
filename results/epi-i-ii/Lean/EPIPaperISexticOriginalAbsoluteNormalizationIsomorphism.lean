import EPIPaperISexticOriginalAbsoluteCanonicalChartComparison

/-! The actual comparison from normalization in the original quotient's
function field is an isomorphism. Use the actual three target opens
on the original source, whose preimages were already identified. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem literalOriginalAbsStdSourceCover :
    (⨆ i : Fin 3, literalOriginalAbsStdSourceOpen K i) = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  let F := literalSexticOriginalToQuotient K
  have hx : F x ∈ (⨆ i : Fin 3, literalOriginalAbsStdOpen K i) :=
    (literalOriginalAbsStdCover K).ge (Set.mem_univ (F x))
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨i, hi⟩

theorem literalOriginalAbsoluteNormalizationToSource_isIntegral [CharZero K] :
    IsIntegralHom (literalOriginalAbsoluteNormalizationToSource K) := by
  let _ : IsFinite (literalSexticOriginalToQuotient K) :=
    literalSexticOriginalToQuotient_isFinite K
  exact inferInstanceAs (IsIntegralHom ((literalOriginalQGenericEmbedding K).normalizationDesc
    (literalOriginalGenericLiftToSource K) (literalSexticOriginalToQuotient K)
    (literalOriginalQGenericEmbedding_factors K)))

theorem literalOriginalAbsStdCanonicalSections_app_isIso [CharZero K] (i : Fin 3) :
    IsIso ((literalOriginalAbsoluteNormalizationToSource K).app
      (literalOriginalAbsStdSourceOpen K i)) := by
  let N := literalOriginalAbsoluteNormalization K
  let c := literalOriginalAbsoluteNormalizationToSource K
  let V := literalOriginalAbsStdSourceOpen K i
  let T := literalOriginalAbsStdNormalizedOpen K i
  let E := literalOriginalAbsoluteNormalizationStdSectionsIso K i
  let hT : T = c ⁻¹ᵁ V := (literalOriginalAbsStdCanonical_preimage K i).symm
  let r : Γ(N, c ⁻¹ᵁ V) ⟶ Γ(N, T) := N.presheaf.map (eqToHom hT).op
  let _ : IsIso r := by
    dsimp only [r]
    infer_instance
  have hApp : literalOriginalAbsStdCanonicalSections K i = c.app V ≫ r := by
    change c.app V ≫ N.presheaf.map (homOfLE hT.le).op =
      c.app V ≫ N.presheaf.map (eqToHom hT).op
    exact congrArg (fun e : T ⟶ c ⁻¹ᵁ V => c.app V ≫ N.presheaf.map e.op)
      (Subsingleton.elim _ _)
  have hIso : IsIso (c.app V ≫ r) :=
    (congrArg (fun z => IsIso z)
      (hApp.symm.trans (literalOriginalAbsStdCanonicalSections_eq_iso_inv K i))).mpr
      (inferInstanceAs (IsIso E.inv))
  let _ : IsIso (c.app V ≫ r) := hIso
  change IsIso (c.app V)
  exact IsIso.of_isIso_comp_right (c.app V) r

theorem literalOriginalAbsoluteNormalizationToSource_isIso [CharZero K] :
    IsIso (literalOriginalAbsoluteNormalizationToSource K) := by
  let c := literalOriginalAbsoluteNormalizationToSource K
  let _ : IsAffineHom c := (literalOriginalAbsoluteNormalizationToSource_isIntegral K).toIsAffineHom
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme.{u})
    (f := c) (literalOriginalAbsStdSourceOpen K) (literalOriginalAbsStdSourceCover K)).mpr ?_
  intro i
  exact (isIso_morphismRestrict_iff_isIso_app c (literalOriginalAbsStdSourceOpen_isAffine K i)).mpr
    (literalOriginalAbsStdCanonicalSections_app_isIso K i)

def literalOriginalAbsoluteNormalizationIsoSource [CharZero K] :
    literalOriginalAbsoluteNormalization K ≅ Proj (grade K) := by
  let _ : IsIso (literalOriginalAbsoluteNormalizationToSource K) :=
    literalOriginalAbsoluteNormalizationToSource_isIso K
  exact asIso (literalOriginalAbsoluteNormalizationToSource K)

theorem literalOriginalAbsoluteNormalizationIsoSource_hom [CharZero K] :
    (literalOriginalAbsoluteNormalizationIsoSource K).hom =
      literalOriginalAbsoluteNormalizationToSource K := rfl

theorem literalOriginalAbsoluteNormalizationIsoSource_over [CharZero K] :
    (literalOriginalAbsoluteNormalizationIsoSource K).hom ≫ literalSexticOriginalToQuotient K =
      literalOriginalAbsoluteNormalizationToQ K :=
  literalOriginalAbsoluteNormalizationToSource_over K

end EPIPaperISexticProj
