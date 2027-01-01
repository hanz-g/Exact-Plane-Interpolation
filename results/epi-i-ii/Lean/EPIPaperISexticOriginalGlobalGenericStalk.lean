import EPIPaperISexticOriginalAGenericStalk
import EPIPaperISexticOriginalSourceGenericPoint

/-! The actual global morphism into the original quotient Proj induces
an isomorphism on the original generic stalk in characteristic zero.
The proof uses the already verified actual chart map and its two open
immersions; it is not an abstract identification of fields. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem literalSexticOriginalToQuotient_mapsGeneric :
    literalSexticOriginalToQuotient K (genericPoint (Proj (grade K))) =
      genericPoint (LiteralSexticQuotientProj K) := by
  let s := literalSourceChartInclusion K 0
  let F := literalSexticOriginalToQuotient K
  let p : Spec (CommRingCat.of (SrcA K)) := literalOriginalSourceAZero K
  let c := literalSexticSourceChartToQuotientProj K 0
  have h₀ : (s ≫ F) p = F (s p) := Scheme.Hom.comp_apply s F p
  have h₁ : (s ≫ F) p = c p :=
    congrArg (fun a : Spec (CommRingCat.of (SrcA K)) ⟶ LiteralSexticQuotientProj K => a p)
      (literalSexticOriginalToQuotient_chart K 0)
  have h₂ : c p = genericPoint (LiteralSexticQuotientProj K) :=
    literalOriginalQ_A_chart_sendsZeroToGeneric K
  have h₃ : F (s p) = F (genericPoint (Proj (grade K))) :=
    congrArg (fun x : Proj (grade K) => F x) (literalOriginalAZero_eq_sourceGeneric K)
  exact h₃.symm.trans (h₀.symm.trans (h₁.trans h₂))

theorem literalSexticOriginalToQuotient_stalkMap_at_originalAZero [CharZero K] :
    IsIso ((literalSexticOriginalToQuotient K).stalkMap
      (literalSourceChartInclusion K 0 (literalOriginalSourceAZero K))) := by
  let B : Scheme.{u} := Spec (CommRingCat.of (SrcA K))
  let A : Scheme.{u} := Spec (CommRingCat.of (AffineImageRing K))
  let P : Scheme.{u} := Proj (grade K)
  let Q : Scheme.{u} := LiteralSexticQuotientProj K
  let p : B := literalOriginalSourceAZero K
  let s : B ⟶ P := literalSourceChartInclusion K 0
  let F : P ⟶ Q := literalSexticOriginalToQuotient K
  let f : B ⟶ A := Spec.map (CommRingCat.ofHom (actualImageFactorRing K))
  let j : A ⟶ Q := originalY0SpecInclusion K
  have hc : s ≫ F = f ≫ j :=
    (literalSexticOriginalToQuotient_chart K 0).trans (literalOriginalQ_A_chartArrow K)
  have hp : (s ≫ F) p = (f ≫ j) p := congrArg (fun a : B ⟶ Q => a p) hc
  let e := Q.presheaf.stalkCongr (Inseparable.of_eq hp)
  have hSt : (s ≫ F).stalkMap p = e.hom ≫ (f ≫ j).stalkMap p :=
    Scheme.Hom.stalkMap_congr_hom (s ≫ F) (f ≫ j) hc p
  let _ : IsIso (f.stalkMap p) := literalOriginalAZeroSpec_stalkMap_isIso K
  let _ : IsIso (j.stalkMap (f p)) :=
    inferInstanceAs (IsIso ((originalY0SpecInclusion K).stalkMap (f p)))
  let _ : IsIso ((f ≫ j).stalkMap p) :=
    (congrArg (fun a => IsIso a) (Scheme.Hom.stalkMap_comp f j p)).mpr
      (inferInstanceAs (IsIso (j.stalkMap (f p) ≫ f.stalkMap p)))
  let _ : IsIso ((s ≫ F).stalkMap p) :=
    (congrArg (fun a => IsIso a) hSt).mpr
      (inferInstanceAs (IsIso (e.hom ≫ (f ≫ j).stalkMap p)))
  let _ : IsIso (F.stalkMap (s p) ≫ s.stalkMap p) :=
    (congrArg (fun a => IsIso a) (Scheme.Hom.stalkMap_comp s F p)).mp
      (inferInstanceAs (IsIso ((s ≫ F).stalkMap p)))
  have hs : IsOpenImmersion s := literalSourceChartInclusion_isOpenImmersion K 0
  let _ : IsIso (s.stalkMap p) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := s)).mp hs).2 p
  change IsIso (F.stalkMap (s p))
  exact IsIso.of_isIso_comp_right (F.stalkMap (s p)) (s.stalkMap p)

theorem literalSexticOriginalToQuotient_stalkMap_at_generic [CharZero K] :
    IsIso ((literalSexticOriginalToQuotient K).stalkMap (genericPoint (Proj (grade K)))) :=
  (congrArg (fun x : Proj (grade K) =>
    IsIso ((literalSexticOriginalToQuotient K).stalkMap x)) (literalOriginalAZero_eq_sourceGeneric K)).mp
      (literalSexticOriginalToQuotient_stalkMap_at_originalAZero K)

end EPIPaperISexticProj
