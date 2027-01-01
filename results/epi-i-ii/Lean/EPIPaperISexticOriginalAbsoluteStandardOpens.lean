import EPIPaperISexticOriginalGlobalFinite
import EPIPaperISexticOriginalAbsoluteGenericPoint

/-! Actual nonempty quotient standard opens, and their actual inverse
images by the original finite sextic map. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

abbrev literalOriginalAbsStdOpen (i : Fin 3) : (LiteralSexticQuotientProj K).Opens :=
  Proj.basicOpen (literalSexticQuotientPiece K)
    (literalSexticGradedQuotientHom K (planeY K i))

abbrev literalOriginalAbsStdSourceOpen (i : Fin 3) : (Proj (grade K)).Opens :=
  literalSexticOriginalToQuotient K ⁻¹ᵁ literalOriginalAbsStdOpen K i

theorem literalOriginalAbsStdOpen_preimage_plane (i : Fin 3) :
    literalSexticOriginalQuotientToPlane K ⁻¹ᵁ Proj.basicOpen (planeGrade K) (planeY K i) =
      literalOriginalAbsStdOpen K i :=
  Proj.map_preimage_basicOpen (literalSexticGradedQuotientHom K)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective (literalSexticGradedQuotientHom K)
      (literalSexticGradedQuotientHom_surjective K)) (planeY K i)

theorem literalOriginalAbsStdSourceOpen_eq (i : Fin 3) :
    literalOriginalAbsStdSourceOpen K i = Proj.basicOpen (grade K) (forms K i) := by
  let F := literalSexticOriginalToQuotient K
  let q := literalSexticOriginalQuotientToPlane K
  let W := Proj.basicOpen (planeGrade K) (planeY K i)
  have hq : q ⁻¹ᵁ W = literalOriginalAbsStdOpen K i :=
    literalOriginalAbsStdOpen_preimage_plane K i
  change F ⁻¹ᵁ literalOriginalAbsStdOpen K i = Proj.basicOpen (grade K) (forms K i)
  exact (congrArg (fun U => F ⁻¹ᵁ U) hq.symm).trans
    ((Scheme.Hom.comp_preimage F q W).symm.trans (literalSexticOriginalToPlane_full_preimage K i))

theorem literalOriginalAbsStdCover :
    (⨆ i : Fin 3, literalOriginalAbsStdOpen K i) = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  let q := literalSexticOriginalQuotientToPlane K
  have hx : q x ∈ (⨆ i : Fin 3, Proj.basicOpen (planeGrade K) (planeY K i)) :=
    (literalSexticOriginalPlane_standardCover K).ge (Set.mem_univ (q x))
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  refine ⟨i, ?_⟩
  rw [← literalOriginalAbsStdOpen_preimage_plane K i]
  exact hi

theorem literalOriginalAbsStdOpen_isAffine (i : Fin 3) :
    IsAffineOpen (literalOriginalAbsStdOpen K i) :=
  Proj.isAffineOpen_basicOpen (literalSexticQuotientPiece K)
    (literalSexticGradedQuotientHom K (planeY K i))
    ((literalSexticGradedQuotientHom K).map_mem (planeY_grade K i)) Nat.zero_lt_one

theorem literalOriginalAbsStdSourceOpen_isAffine (i : Fin 3) :
    IsAffineOpen (literalOriginalAbsStdSourceOpen K i) := by
  let _ : IsFinite (literalSexticOriginalToQuotient K) :=
    literalSexticOriginalToQuotient_isFinite K
  exact (literalOriginalAbsStdOpen_isAffine K i).preimage (literalSexticOriginalToQuotient K)

private theorem literalOriginalAbsForm_ne_zero (i : Fin 3) : forms K i ≠ 0 := by
  rcases ((show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 from by decide) i) with rfl | rfl | rfl
  · rw [forms_0]
    exact mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero (R := K) (0 : Fin 2)))
      (pow_ne_zero _ (MvPolynomial.X_ne_zero (R := K) (1 : Fin 2)))
  · intro h
    rw [forms_1] at h
    have hx := congrArg (fun p : Poly K =>
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then (1 : K) else 0) p) h
    simp [formB, coordX, coordZ] at hx
  · intro h
    rw [forms_2] at h
    have hx := congrArg (fun p : Poly K =>
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then (0 : K) else 1) p) h
    simp [formC, coordX, coordZ] at hx

private theorem literalOriginalAbsStdElement_ne_zero (i : Fin 3) :
    literalSexticGradedQuotientHom K (planeY K i) ≠ 0 := by
  intro h
  change literalSexticProjectiveQuotient K (planeY K i) = 0 at h
  have hz := (literalSexticProjectiveQuotient_eq_zero_iff K (planeY K i)).mp h
  exact literalOriginalAbsForm_ne_zero K i ((literalSexticSubstitution_Y K i).symm.trans hz)

private def literalOriginalAbsQZero : LiteralSexticQuotientProj K := by
  let x := Classical.choice
    (E0AlgebraicSpecialization.originalSexticQuotientProj_nonempty K)
  exact ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance,
    fun h => x.not_irrelevant_le (h.trans bot_le)⟩

theorem literalOriginalAbsStdOpen_hasGeneric (i : Fin 3) :
    genericPoint (LiteralSexticQuotientProj K) ∈ literalOriginalAbsStdOpen K i := by
  apply ((genericPoint_spec (LiteralSexticQuotientProj K)).mem_open_set_iff
    (literalOriginalAbsStdOpen K i).isOpen).mpr
  refine ⟨literalOriginalAbsQZero K, ?_⟩
  rw [Set.univ_inter]
  change literalSexticGradedQuotientHom K (planeY K i) ∉
    (⊥ : HomogeneousIdeal (literalSexticQuotientPiece K)).toIdeal
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot]
  exact literalOriginalAbsStdElement_ne_zero K i

theorem literalOriginalAbsStdSourceOpen_hasGeneric (i : Fin 3) :
    genericPoint (Proj (grade K)) ∈ literalOriginalAbsStdSourceOpen K i := by
  change literalSexticOriginalToQuotient K (genericPoint (Proj (grade K))) ∈
    literalOriginalAbsStdOpen K i
  rw [literalSexticOriginalToQuotient_mapsGeneric]
  exact literalOriginalAbsStdOpen_hasGeneric K i

instance literalOriginalAbsStdOpen_nonempty (i : Fin 3) :
    Nonempty (literalOriginalAbsStdOpen K i) :=
  ⟨⟨genericPoint _, literalOriginalAbsStdOpen_hasGeneric K i⟩⟩

instance literalOriginalAbsStdSourceOpen_nonempty (i : Fin 3) :
    Nonempty (literalOriginalAbsStdSourceOpen K i) :=
  ⟨⟨genericPoint _, literalOriginalAbsStdSourceOpen_hasGeneric K i⟩⟩

end EPIPaperISexticProj
