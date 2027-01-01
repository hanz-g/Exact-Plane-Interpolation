import EPIPaperICobleStandardBinaryProjCoefficient

/-! The projective coordinate change at the reciprocal Euler chart, ordered
(τ,g∞) to (δg∞−τ,g∞). This is the actual opposite shear, not the finite
affine formula with y simply replaced by x. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (D : Type u) [CommRing D]
private abbrev A := MvPolynomial (Fin 2) D
private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 2) D
private abbrev C : D →+* A D := MvPolynomial.C
private abbrev T : Fin 2 → A D := MvPolynomial.X

private def infCoords (δ : D) (i : Fin 2) : A D :=
  if i = 0 then C D δ * T D 1 - T D 0 else T D 1

private theorem infCoords_homogeneous (δ : D) (i : Fin 2) : (infCoords D δ i).IsHomogeneous 1 := by
  by_cases h : i=0
  · rw [infCoords,ite_eq_left h]
    exact (MvPolynomial.isHomogeneous_C_mul_X δ 1).sub (MvPolynomial.isHomogeneous_X D 0)
  · rw [infCoords,ite_eq_right h]
    exact MvPolynomial.isHomogeneous_X D 1

def standardBinaryEulerInfinityGraded (δ : D) : G D →+*ᵍ G D where
  toRingHom := (MvPolynomial.aeval (R := D) (infCoords D δ)).toRingHom
  map_mem := by
    intro n p hp
    let a : A D →ₐ[D] A D := MvPolynomial.aeval (infCoords D δ)
    have ha : a.toRingHom p = a p := rfl
    have hz : (a p).IsHomogeneous n := by
      simpa only [one_mul] using
        (((MvPolynomial.mem_homogeneousSubmodule n p).mp hp).aeval
          (infCoords D δ) (infCoords_homogeneous D δ))
    exact (MvPolynomial.mem_homogeneousSubmodule n (a.toRingHom p)).mpr
      ((congrArg (fun x : A D => x.IsHomogeneous n) ha).mpr hz)

private theorem infinity_C (δ a : D) : standardBinaryEulerInfinityGraded D δ (C D a) = C D a :=
  MvPolynomial.aeval_C (f := infCoords D δ) a

private theorem infinity_X0 (δ : D) :
    standardBinaryEulerInfinityGraded D δ (T D 0) = C D δ*T D 1-T D 0 :=
  (MvPolynomial.aeval_X (R := D) (infCoords D δ) 0).trans (ite_eq_left rfl)

private theorem infinity_X1 (δ : D) : standardBinaryEulerInfinityGraded D δ (T D 1) = T D 1 :=
  (MvPolynomial.aeval_X (R := D) (infCoords D δ) 1).trans (ite_eq_right (by decide))

private theorem infinity_involution (δ : D) :
    Function.Involutive (standardBinaryEulerInfinityGraded D δ) := by
  let E := standardBinaryEulerInfinityGraded D δ
  have h : E.toRingHom.comp E.toRingHom = RingHom.id (A D) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change E (E (C D a)) = C D a
      exact (congrArg E (infinity_C D δ a)).trans (infinity_C D δ a)
    · intro i
      fin_cases i
      · change E (E (T D 0)) = T D 0
        calc
          _ = E (C D δ*T D 1-T D 0) := congrArg E (infinity_X0 D δ)
          _ = _ := by
            have hM : E (C D δ*T D 1) = C D δ*T D 1 :=
              (map_mul E _ _).trans (congrArg₂ (· * ·) (infinity_C D δ δ) (infinity_X1 D δ))
            exact (map_sub E _ _).trans
              ((congrArg₂ (· - ·) hM (infinity_X0 D δ)).trans (sub_sub_cancel _ _))
      · change E (E (T D 1)) = T D 1
        exact (congrArg E (infinity_X1 D δ)).trans (infinity_X1 D δ)
  exact RingHom.congr_fun h

def standardBinaryEulerInfinityChangeIso (δ : D) : Proj (G D) ≅ Proj (G D) :=
  Proj.mapIso (standardBinaryEulerInfinityGraded D δ) (standardBinaryEulerInfinityGraded D δ)
    (infinity_involution D δ) (infinity_involution D δ)

theorem standardBinaryEulerInfinityChangeIso_preimage (δ : D) :
    (standardBinaryEulerInfinityChangeIso D δ).hom ⁻¹ᵁ Proj.basicOpen (G D) (T D 0) =
      Proj.basicOpen (G D) (C D δ*T D 1-T D 0) ∧
    (standardBinaryEulerInfinityChangeIso D δ).hom ⁻¹ᵁ Proj.basicOpen (G D) (T D 1) =
      Proj.basicOpen (G D) (T D 1) := by
  let E := standardBinaryEulerInfinityGraded D δ
  let hE := HomogeneousIdeal.irrelevant_le_map_of_surjective E (infinity_involution D δ).surjective
  change (Proj.map E hE) ⁻¹ᵁ _ = _ ∧ (Proj.map E hE) ⁻¹ᵁ _ = _
  exact ⟨(Proj.map_preimage_basicOpen E hE _).trans (congrArg (Proj.basicOpen (G D)) (infinity_X0 D δ)),
    (Proj.map_preimage_basicOpen E hE _).trans (congrArg (Proj.basicOpen (G D)) (infinity_X1 D δ))⟩

theorem standardBinaryEulerInfinityChangeIso_over_coefficient (δ : D) :
    (standardBinaryEulerInfinityChangeIso D δ).hom ≫ standardBinaryProjection D =
      standardBinaryProjection D := by
  let E := standardBinaryEulerInfinityGraded D δ
  let hE := HomogeneousIdeal.irrelevant_le_map_of_surjective E (infinity_involution D δ).surjective
  change Proj.map E hE ≫ Proj.toSpecCoeff (G D) = Proj.toSpecCoeff (G D)
  apply Proj.map_toSpecCoeff
  intro a
  apply Subtype.ext
  change standardBinaryEulerInfinityGraded D δ (C D a) = C D a
  exact infinity_C D δ a

end EPIPaperI.CobleSecondBlowupChart
