import EPIPaperICobleSecondNativeReesSectionGradedMap
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.RingTheory.ReesAlgebra.BaseChange

/-! The canonical coefficientwise native Rees transition is cartesian
for flat affine restriction. It is not a chosen isomorphism between
anonymous affine charts. -/
noncomputable section

namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.GradedAlgebra reesAlgebra Polynomial
open scoped TensorProduct

universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal A)

private abbrev F := nativeReesSectionGradedMap (algebraMap A B)
  (show I.map (algebraMap A B) ≤ I.map (algebraMap A B) from le_rfl)
private abbrev C₀ := baseChangeMap B (reesAlgebra.grade I)
private abbrev C₁ := (baseChangeGradedAlgHom I B).toGradedRingHom

theorem nativeReesFlatTransition_graded_eq :
    F (B := B) I = (C₁ (B := B) I).comp (C₀ (B := B) I) := by
  apply GradedRingHom.ext
  intro x
  apply Subtype.ext
  change (x : A[X]).map (algebraMap A B) =
    (baseChangeHom I B (1 ⊗ₜ[A] x) : B[X])
  exact ((coe_baseChangeHom_tmul I B 1 x).trans (one_smul B _)).symm

private theorem h₀ : HomogeneousIdeal.irrelevant (fun n ↦ (reesAlgebra.grade I n).baseChange B) ≤
    (HomogeneousIdeal.irrelevant (reesAlgebra.grade I)).map (C₀ (B := B) I) :=
  HomogeneousIdeal.irrelevant_le_map_baseChangeMap B (reesAlgebra.grade I)

private theorem h₁ :
    HomogeneousIdeal.irrelevant (reesAlgebra.grade (I.map (algebraMap A B))) ≤
      (HomogeneousIdeal.irrelevant (fun n ↦ (reesAlgebra.grade I n).baseChange B)).map
        (C₁ (B := B) I) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _ (baseChangeGradedAlgHom_surjective I B)

theorem nativeReesFlatTransition_relevant :
    HomogeneousIdeal.irrelevant (reesAlgebra.grade (I.map (algebraMap A B))) ≤
      (HomogeneousIdeal.irrelevant (reesAlgebra.grade I)).map (F (B := B) I) := by
  rw [nativeReesFlatTransition_graded_eq I]
  exact HomogeneousIdeal.irrelevant_le_map_comp (h₀ (B := B) I) (h₁ (B := B) I)

abbrev nativeReesFlatTransition :
    Proj (reesAlgebra.grade (I.map (algebraMap A B))) ⟶ Proj (reesAlgebra.grade I) :=
  Proj.map (F (B := B) I) (nativeReesFlatTransition_relevant I)

theorem nativeReesFlatTransition_cartesian [Module.Flat A B] :
    IsPullback (nativeReesFlatTransition (B := B) I)
      (Proj.toSpecCoeff (reesAlgebra.grade (I.map (algebraMap A B))))
      (Proj.toSpecCoeff (reesAlgebra.grade I))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  let G := reesAlgebra.grade I
  let H := reesAlgebra.grade (I.map (algebraMap A B))
  let p : Proj G ⟶ Spec (CommRingCat.of A) := Proj.toSpecCoeff G
  let q : Proj H ⟶ Spec (CommRingCat.of B) := Proj.toSpecCoeff H
  let i := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let f := nativeReesFlatTransition (B := B) I
  let e₀ := Proj.mapIso (C₁ (B := B) I) (baseChangeGradedAlgHomSymm I B).toGradedRingHom
    (baseChangeGradedAlgHom_rightInverse I B) (baseChangeGradedAlgHom_leftInverse I B)
  let e : Proj H ≅ pullback p i := e₀ ≪≫ Proj.baseChangeIso G B
  have hf : f = Proj.map (C₁ (B := B) I) (h₁ (B := B) I) ≫
      Proj.baseChangeProjection G B := by
    have hc := HomogeneousIdeal.irrelevant_le_map_comp (h₀ (B := B) I) (h₁ (B := B) I)
    have he := Proj.map_congr (nativeReesFlatTransition_graded_eq (B := B) I)
      (nativeReesFlatTransition_relevant (B := B) I) hc
    have hm := Proj.map_comp (C₀ (B := B) I) (C₁ (B := B) I)
      (h₀ (B := B) I) (h₁ (B := B) I)
    exact he.trans (hm.trans
      (congrArg (fun a => Proj.map (C₁ (B := B) I) (h₁ (B := B) I) ≫ a)
        (Proj.baseChangeProjection_def G B).symm))
  have hf' : e.hom ≫ pullback.fst p i = f := by
    change (e₀.hom ≫ (Proj.baseChangeIso G B).hom) ≫ pullback.fst p i = f
    rw [Category.assoc, Proj.baseChangeIso_hom_fst, Proj.mapIso_hom]
    exact hf.symm
  have hq' : e.hom ≫ pullback.snd p i = q := by
    change (e₀.hom ≫ (Proj.baseChangeIso G B).hom) ≫ pullback.snd p i = q
    rw [Category.assoc, Proj.baseChangeIso_hom_snd, Proj.mapIso_hom]
    refine Proj.map_toSpecCoeff (fun n : ℕ => (G n).baseChange B)
      (C₁ (B := B) I) (h₁ (B := B) I) (fun b => Subtype.ext ?_)
    exact (baseChangeHom I B).commutes b
  have hComm : f ≫ p = q ≫ i := by
    rw [← hf', ← hq', Category.assoc, Category.assoc, pullback.condition]
  exact IsPullback.of_iso_pullback ⟨hComm⟩ e hf' hq'

end EPIPaperI.CobleSecondBlowupChart
