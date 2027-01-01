import EPIPaperICobleStandardBinaryEulerChangeIso

/-! A genuine polynomial determinant-minus-one change of the binary
Proj over its coefficient ring. Specializes to the translated reciprocal
rows without inverting 1+shift*x. All coordinates are homogeneous of
degree one, and the inverse is the actual adjugate. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (D : Type u) [CommRing D]
private abbrev A := MvPolynomial (Fin 2) D
private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 2) D
private abbrev C : D →+* A D := MvPolynomial.C
private abbrev T : Fin 2 → A D := MvPolynomial.X

private def pairCoords (a b c d : D) (i : Fin 2) : A D :=
  if i=0 then C D a*T D 0+C D b*T D 1 else C D c*T D 0+C D d*T D 1

private theorem pairCoords_homogeneous (a b c d : D) (i : Fin 2) :
    (pairCoords D a b c d i).IsHomogeneous 1 := by
  by_cases h : i=0
  · rw [pairCoords,ite_eq_left h]
    exact (MvPolynomial.isHomogeneous_C_mul_X a 0).add (MvPolynomial.isHomogeneous_C_mul_X b 1)
  · rw [pairCoords,ite_eq_right h]
    exact (MvPolynomial.isHomogeneous_C_mul_X c 0).add (MvPolynomial.isHomogeneous_C_mul_X d 1)

def standardBinaryLinearPairGraded (a b c d : D) : G D →+*ᵍ G D where
  toRingHom := (MvPolynomial.aeval (R := D) (pairCoords D a b c d)).toRingHom
  map_mem := by
    intro n p hp
    let f : A D →ₐ[D] A D := MvPolynomial.aeval (pairCoords D a b c d)
    have hf : f.toRingHom p = f p := rfl
    have hz : (f p).IsHomogeneous n := by
      simpa only [one_mul] using
        (((MvPolynomial.mem_homogeneousSubmodule n p).mp hp).aeval
          (pairCoords D a b c d) (pairCoords_homogeneous D a b c d))
    exact (MvPolynomial.mem_homogeneousSubmodule n (f.toRingHom p)).mpr
      ((congrArg (fun x : A D => x.IsHomogeneous n) hf).mpr hz)

theorem standardBinaryLinearPairGraded_C (a b c d z : D) :
    standardBinaryLinearPairGraded D a b c d (C D z) = C D z :=
  MvPolynomial.aeval_C (f := pairCoords D a b c d) z
theorem standardBinaryLinearPairGraded_X0 (a b c d : D) :
    standardBinaryLinearPairGraded D a b c d (T D 0) = C D a*T D 0+C D b*T D 1 :=
  (MvPolynomial.aeval_X (R := D) (pairCoords D a b c d) 0).trans (ite_eq_left rfl)
theorem standardBinaryLinearPairGraded_X1 (a b c d : D) :
    standardBinaryLinearPairGraded D a b c d (T D 1) = C D c*T D 0+C D d*T D 1 :=
  (MvPolynomial.aeval_X (R := D) (pairCoords D a b c d) 1).trans (ite_eq_right (by decide))

private theorem pair_right_inverse (a b c d : D) (hdet : a*d-b*c= -1) :
    Function.RightInverse (standardBinaryLinearPairGraded D (-d) b c (-a))
      (standardBinaryLinearPairGraded D a b c d) := by
  let E := standardBinaryLinearPairGraded D a b c d
  let I := standardBinaryLinearPairGraded D (-d) b c (-a)
  have hD : C D a*C D d-C D b*C D c= -(1:A D) := by
    simpa only [map_sub,map_mul,map_neg,map_one] using congrArg (C D) hdet
  have EC (z : D) : E (C D z)=C D z := standardBinaryLinearPairGraded_C D a b c d z
  have IC (z : D) : I (C D z)=C D z := standardBinaryLinearPairGraded_C D (-d) b c (-a) z
  have E0 : E (T D 0)=C D a*T D 0+C D b*T D 1 := standardBinaryLinearPairGraded_X0 D a b c d
  have E1 : E (T D 1)=C D c*T D 0+C D d*T D 1 := standardBinaryLinearPairGraded_X1 D a b c d
  have I0 : I (T D 0)=C D (-d)*T D 0+C D b*T D 1 :=
    standardBinaryLinearPairGraded_X0 D (-d) b c (-a)
  have I1 : I (T D 1)=C D c*T D 0+C D (-a)*T D 1 :=
    standardBinaryLinearPairGraded_X1 D (-d) b c (-a)
  have h : E.toRingHom.comp I.toRingHom = RingHom.id (A D) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change E (I (C D z)) = C D z
      exact (congrArg E (IC z)).trans (EC z)
    · intro i
      fin_cases i
      · change E (I (T D 0)) = T D 0
        rw [I0]
        calc
          _ = C D (-d)*E (T D 0)+C D b*E (T D 1) := by
            simp only [map_add,map_mul,EC]
          _ = -(C D a*C D d-C D b*C D c)*T D 0 := by rw [E0,E1,map_neg]; ring
          _ = _ := by rw [hD,neg_neg,one_mul]
      · change E (I (T D 1)) = T D 1
        rw [I1]
        calc
          _ = C D c*E (T D 0)+C D (-a)*E (T D 1) := by
            simp only [map_add,map_mul,EC]
          _ = -(C D a*C D d-C D b*C D c)*T D 1 := by rw [E0,E1,map_neg]; ring
          _ = _ := by rw [hD,neg_neg,one_mul]
  exact RingHom.congr_fun h

private theorem pair_left_inverse (a b c d : D) (hdet : a*d-b*c= -1) :
    Function.LeftInverse (standardBinaryLinearPairGraded D (-d) b c (-a))
      (standardBinaryLinearPairGraded D a b c d) := by
  have h : (-d)*(-a)-b*c= -1 := by calc
    _ = a*d-b*c := by ring
    _ = _ := hdet
  simpa only [Function.RightInverse,neg_neg] using (pair_right_inverse D (-d) b c (-a) h)

def standardBinaryDetNegOneChangeIso (a b c d : D) (hdet : a*d-b*c= -1) : Proj (G D) ≅ Proj (G D) :=
  Proj.mapIso (standardBinaryLinearPairGraded D a b c d)
    (standardBinaryLinearPairGraded D (-d) b c (-a))
    (pair_right_inverse D a b c d hdet) (pair_left_inverse D a b c d hdet)

theorem standardBinaryDetNegOneChangeIso_preimage (a b c d : D) (hdet : a*d-b*c= -1) :
    (standardBinaryDetNegOneChangeIso D a b c d hdet).hom ⁻¹ᵁ Proj.basicOpen (G D) (T D 0) =
      Proj.basicOpen (G D) (C D a*T D 0+C D b*T D 1) ∧
    (standardBinaryDetNegOneChangeIso D a b c d hdet).hom ⁻¹ᵁ Proj.basicOpen (G D) (T D 1) =
      Proj.basicOpen (G D) (C D c*T D 0+C D d*T D 1) := by
  let E := standardBinaryLinearPairGraded D a b c d
  let hE := HomogeneousIdeal.irrelevant_le_map_of_surjective E (pair_right_inverse D a b c d hdet).surjective
  change (Proj.map E hE) ⁻¹ᵁ _ = _ ∧ (Proj.map E hE) ⁻¹ᵁ _ = _
  exact ⟨(Proj.map_preimage_basicOpen E hE _).trans
      (congrArg (Proj.basicOpen (G D)) (standardBinaryLinearPairGraded_X0 D a b c d)),
    (Proj.map_preimage_basicOpen E hE _).trans
      (congrArg (Proj.basicOpen (G D)) (standardBinaryLinearPairGraded_X1 D a b c d))⟩

theorem standardBinaryDetNegOneChangeIso_over_coefficient (a b c d : D) (hdet : a*d-b*c= -1) :
    (standardBinaryDetNegOneChangeIso D a b c d hdet).hom ≫ standardBinaryProjection D =
      standardBinaryProjection D := by
  let E := standardBinaryLinearPairGraded D a b c d
  let hE := HomogeneousIdeal.irrelevant_le_map_of_surjective E (pair_right_inverse D a b c d hdet).surjective
  change Proj.map E hE ≫ Proj.toSpecCoeff (G D) = Proj.toSpecCoeff (G D)
  apply Proj.map_toSpecCoeff
  intro z
  apply Subtype.ext
  change standardBinaryLinearPairGraded D a b c d (C D z) = C D z
  exact standardBinaryLinearPairGraded_C D a b c d z

private theorem translatedReciprocal_det (shift x : D) :
    (-(1-2*shift*x))*(1+shift*x)^2-x^2*(3*shift^2+2*shift^3*x) = -1 := by ring

def standardBinaryTranslatedReciprocalChangeIso (shift x : D) : Proj (G D) ≅ Proj (G D) :=
  standardBinaryDetNegOneChangeIso D (-(1-2*shift*x)) (x^2)
    (3*shift^2+2*shift^3*x) ((1+shift*x)^2) (translatedReciprocal_det D shift x)

theorem standardBinaryTranslatedReciprocalChangeIso_over_coefficient (shift x : D) :
    (standardBinaryTranslatedReciprocalChangeIso D shift x).hom ≫ standardBinaryProjection D =
      standardBinaryProjection D :=
  standardBinaryDetNegOneChangeIso_over_coefficient D _ _ _ _ (translatedReciprocal_det D shift x)

theorem standardBinaryTranslatedReciprocalChangeIso_preimage (shift x : D) :
    (standardBinaryTranslatedReciprocalChangeIso D shift x).hom ⁻¹ᵁ Proj.basicOpen (G D) (T D 0) =
      Proj.basicOpen (G D) (C D (-(1-2*shift*x))*T D 0+C D (x^2)*T D 1) ∧
    (standardBinaryTranslatedReciprocalChangeIso D shift x).hom ⁻¹ᵁ Proj.basicOpen (G D) (T D 1) =
      Proj.basicOpen (G D) (C D (3*shift^2+2*shift^3*x)*T D 0+C D ((1+shift*x)^2)*T D 1) :=
  standardBinaryDetNegOneChangeIso_preimage D _ _ _ _ (translatedReciprocal_det D shift x)

end EPIPaperI.CobleSecondBlowupChart
