import EPIPaperICobleStandardBinaryProjCoefficient

/-! The exact Euler change from native centre coordinates ordered (τ,g)
to (L,M)=(g,τ+δg) on the same binary Proj. This does not choose δ or the
centre parameters; it allows the verified native pair to use this frame. -/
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

private def ECoords (δ : D) (i : Fin 2) : A D :=
  if i = 0 then T D 1 else T D 0 + C D δ * T D 1

private def ICoords (δ : D) (i : Fin 2) : A D :=
  if i = 0 then T D 1 - C D δ * T D 0 else T D 0

private theorem ECoords_homogeneous (δ : D) (i : Fin 2) : (ECoords D δ i).IsHomogeneous 1 := by
  by_cases h : i=0
  · rw [ECoords,ite_eq_left h]
    exact MvPolynomial.isHomogeneous_X D 1
  · rw [ECoords,ite_eq_right h]
    exact (MvPolynomial.isHomogeneous_X D 0).add (MvPolynomial.isHomogeneous_C_mul_X δ 1)

private theorem ICoords_homogeneous (δ : D) (i : Fin 2) : (ICoords D δ i).IsHomogeneous 1 := by
  by_cases h : i=0
  · rw [ICoords,ite_eq_left h]
    exact (MvPolynomial.isHomogeneous_X D 1).sub (MvPolynomial.isHomogeneous_C_mul_X δ 0)
  · rw [ICoords,ite_eq_right h]
    exact MvPolynomial.isHomogeneous_X D 0

def standardBinaryEulerGraded (δ : D) : G D →+*ᵍ G D where
  toRingHom := (MvPolynomial.aeval (R := D) (ECoords D δ)).toRingHom
  map_mem := by
    intro n p hp
    let a : A D →ₐ[D] A D := MvPolynomial.aeval (ECoords D δ)
    have ha : a.toRingHom p = a p := rfl
    have hz : (a p).IsHomogeneous n := by
      simpa only [one_mul] using
        (((MvPolynomial.mem_homogeneousSubmodule n p).mp hp).aeval
          (ECoords D δ) (ECoords_homogeneous D δ))
    exact (MvPolynomial.mem_homogeneousSubmodule n (a.toRingHom p)).mpr
      ((congrArg (fun x : A D => x.IsHomogeneous n) ha).mpr hz)

private def standardBinaryEulerInverseGraded (δ : D) : G D →+*ᵍ G D where
  toRingHom := (MvPolynomial.aeval (R := D) (ICoords D δ)).toRingHom
  map_mem := by
    intro n p hp
    let a : A D →ₐ[D] A D := MvPolynomial.aeval (ICoords D δ)
    have ha : a.toRingHom p = a p := rfl
    have hz : (a p).IsHomogeneous n := by
      simpa only [one_mul] using
        (((MvPolynomial.mem_homogeneousSubmodule n p).mp hp).aeval
          (ICoords D δ) (ICoords_homogeneous D δ))
    exact (MvPolynomial.mem_homogeneousSubmodule n (a.toRingHom p)).mpr
      ((congrArg (fun x : A D => x.IsHomogeneous n) ha).mpr hz)

private theorem E_C (δ a : D) : standardBinaryEulerGraded D δ (C D a) = C D a :=
  MvPolynomial.aeval_C (f := ECoords D δ) a
private theorem I_C (δ a : D) : standardBinaryEulerInverseGraded D δ (C D a) = C D a :=
  MvPolynomial.aeval_C (f := ICoords D δ) a

private theorem E_X0 (δ : D) : standardBinaryEulerGraded D δ (T D 0) = T D 1 :=
  (MvPolynomial.aeval_X (R := D) (ECoords D δ) 0).trans (ite_eq_left rfl)
private theorem E_X1 (δ : D) : standardBinaryEulerGraded D δ (T D 1) = T D 0+C D δ*T D 1 :=
  (MvPolynomial.aeval_X (R := D) (ECoords D δ) 1).trans (ite_eq_right (by decide))
private theorem I_X0 (δ : D) : standardBinaryEulerInverseGraded D δ (T D 0) = T D 1-C D δ*T D 0 :=
  (MvPolynomial.aeval_X (R := D) (ICoords D δ) 0).trans (ite_eq_left rfl)
private theorem I_X1 (δ : D) : standardBinaryEulerInverseGraded D δ (T D 1) = T D 0 :=
  (MvPolynomial.aeval_X (R := D) (ICoords D δ) 1).trans (ite_eq_right (by decide))

private theorem E_I (δ : D) :
    Function.RightInverse (standardBinaryEulerInverseGraded D δ) (standardBinaryEulerGraded D δ) := by
  let E := standardBinaryEulerGraded D δ
  let I := standardBinaryEulerInverseGraded D δ
  have h : E.toRingHom.comp I.toRingHom = RingHom.id (A D) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change E (I (C D a)) = C D a
      exact (congrArg E (I_C D δ a)).trans (E_C D δ a)
    · intro i
      fin_cases i
      · change E (I (T D 0)) = T D 0
        calc
          _ = E (T D 1-C D δ*T D 0) := congrArg E (I_X0 D δ)
          _ = _ := by
            have hM : E (C D δ*T D 0) = C D δ*T D 1 :=
              (map_mul E _ _).trans (congrArg₂ (· * ·) (E_C D δ δ) (E_X0 D δ))
            exact (map_sub E _ _).trans
              ((congrArg₂ (· - ·) (E_X1 D δ) hM).trans (add_sub_cancel_right _ _))
      · change E (I (T D 1)) = T D 1
        exact (congrArg E (I_X1 D δ)).trans (E_X0 D δ)
  exact RingHom.congr_fun h

private theorem I_E (δ : D) :
    Function.LeftInverse (standardBinaryEulerInverseGraded D δ) (standardBinaryEulerGraded D δ) := by
  let E := standardBinaryEulerGraded D δ
  let I := standardBinaryEulerInverseGraded D δ
  have h : I.toRingHom.comp E.toRingHom = RingHom.id (A D) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change I (E (C D a)) = C D a
      exact (congrArg I (E_C D δ a)).trans (I_C D δ a)
    · intro i
      fin_cases i
      · change I (E (T D 0)) = T D 0
        exact (congrArg I (E_X0 D δ)).trans (I_X1 D δ)
      · change I (E (T D 1)) = T D 1
        calc
          _ = I (T D 0+C D δ*T D 1) := congrArg I (E_X1 D δ)
          _ = _ := by
            have hM : I (C D δ*T D 1) = C D δ*T D 0 :=
              (map_mul I _ _).trans (congrArg₂ (· * ·) (I_C D δ δ) (I_X1 D δ))
            exact (map_add I _ _).trans
              ((congrArg₂ (· + ·) (I_X0 D δ) hM).trans (sub_add_cancel _ _))
  exact RingHom.congr_fun h

def standardBinaryEulerChangeIso (δ : D) : Proj (G D) ≅ Proj (G D) :=
  Proj.mapIso (standardBinaryEulerGraded D δ) (standardBinaryEulerInverseGraded D δ) (E_I D δ) (I_E D δ)

theorem standardBinaryEulerChangeIso_preimage (δ : D) :
    (standardBinaryEulerChangeIso D δ).hom ⁻¹ᵁ Proj.basicOpen (G D) (T D 0) =
      Proj.basicOpen (G D) (T D 1) ∧
    (standardBinaryEulerChangeIso D δ).hom ⁻¹ᵁ Proj.basicOpen (G D) (T D 1) =
      Proj.basicOpen (G D) (T D 0+C D δ*T D 1) := by
  let E := standardBinaryEulerGraded D δ
  let hE := HomogeneousIdeal.irrelevant_le_map_of_surjective E (E_I D δ).surjective
  change (Proj.map E hE) ⁻¹ᵁ _ = _ ∧ (Proj.map E hE) ⁻¹ᵁ _ = _
  exact ⟨(Proj.map_preimage_basicOpen E hE _).trans (congrArg (Proj.basicOpen (G D)) (E_X0 D δ)),
    (Proj.map_preimage_basicOpen E hE _).trans (congrArg (Proj.basicOpen (G D)) (E_X1 D δ))⟩

theorem standardBinaryEulerChangeIso_over_coefficient (δ : D) :
    (standardBinaryEulerChangeIso D δ).hom ≫ standardBinaryProjection D =
      standardBinaryProjection D := by
  let E := standardBinaryEulerGraded D δ
  let hE := HomogeneousIdeal.irrelevant_le_map_of_surjective E (E_I D δ).surjective
  change Proj.map E hE ≫ Proj.toSpecCoeff (G D) = Proj.toSpecCoeff (G D)
  apply Proj.map_toSpecCoeff
  intro a
  apply Subtype.ext
  change standardBinaryEulerGraded D δ (C D a) = C D a
  exact E_C D δ a

end EPIPaperI.CobleSecondBlowupChart
