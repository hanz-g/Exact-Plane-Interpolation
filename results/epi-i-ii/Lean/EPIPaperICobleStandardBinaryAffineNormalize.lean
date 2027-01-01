import EPIPaperICobleStandardBinaryProjCoefficient

/-! An affine coframe normalization on the very same standard binary
Proj: (τ,F) is changed to (τ,aF−cτ). The coefficients live in the
actual centre quotient for the W application, so lifting a unit to the
ambient first Rees ring is not an assumption. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (D : Type u) [CommRing D]
private abbrev A := MvPolynomial (Fin 2) D
private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 2) D
private abbrev C : D →+* A D := MvPolynomial.C
private abbrev X : Fin 2 → A D := MvPolynomial.X

private def coords (a c : D) (i : Fin 2) : A D :=
  if i=0 then X D 0 else C D a*X D 1-C D c*X D 0

private theorem coords_grade (a c : D) (i : Fin 2) :
    (coords D a c i).IsHomogeneous 1 := by
  by_cases h : i=0
  · rw [coords,ite_eq_left h]
    exact MvPolynomial.isHomogeneous_X D 0
  · rw [coords,ite_eq_right h]
    exact (MvPolynomial.isHomogeneous_C_mul_X a 1).sub (MvPolynomial.isHomogeneous_C_mul_X c 0)

def standardBinaryAffineNormalizeGraded (a c : D) : G D →+*ᵍ G D where
  toRingHom := (MvPolynomial.aeval (R := D) (coords D a c)).toRingHom
  map_mem := by
    intro n p hp
    let f : A D →ₐ[D] A D := MvPolynomial.aeval (coords D a c)
    change f p ∈ G D n
    exact (MvPolynomial.mem_homogeneousSubmodule n (f p)).mpr (by
      simpa only [one_mul] using
        (((MvPolynomial.mem_homogeneousSubmodule n p).mp hp).aeval
          (coords D a c) (coords_grade D a c)))

theorem standardBinaryAffineNormalize_C (a c d : D) :
    standardBinaryAffineNormalizeGraded D a c (C D d) = C D d :=
  MvPolynomial.aeval_C (f := coords D a c) d

theorem standardBinaryAffineNormalize_X0 (a c : D) :
    standardBinaryAffineNormalizeGraded D a c (X D 0) = X D 0 :=
  (MvPolynomial.aeval_X (R := D) (coords D a c) 0).trans (ite_eq_left rfl)

theorem standardBinaryAffineNormalize_X1 (a c : D) :
    standardBinaryAffineNormalizeGraded D a c (X D 1) = C D a*X D 1-C D c*X D 0 :=
  (MvPolynomial.aeval_X (R := D) (coords D a c) 1).trans (ite_eq_right (by decide))

private theorem normalize_comp_inverse (a c b d : D) (hb : b*a=1) (hd : b*c+d=0) :
    Function.RightInverse (standardBinaryAffineNormalizeGraded D b d)
      (standardBinaryAffineNormalizeGraded D a c) := by
  let f := standardBinaryAffineNormalizeGraded D a c
  let g := standardBinaryAffineNormalizeGraded D b d
  have h : f.toRingHom.comp g.toRingHom = RingHom.id (A D) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change f (g (C D r)) = C D r
      exact (congrArg f (standardBinaryAffineNormalize_C D b d r)).trans
        (standardBinaryAffineNormalize_C D a c r)
    · intro i
      fin_cases i
      · change f (g (X D 0)) = X D 0
        exact (congrArg f (standardBinaryAffineNormalize_X0 D b d)).trans
          (standardBinaryAffineNormalize_X0 D a c)
      · change f (g (X D 1)) = X D 1
        calc
          _ = f (C D b*X D 1-C D d*X D 0) :=
            congrArg f (standardBinaryAffineNormalize_X1 D b d)
          _ = C D b*(C D a*X D 1-C D c*X D 0)-C D d*X D 0 := by
            rw [map_sub,map_mul,map_mul,standardBinaryAffineNormalize_C,
              standardBinaryAffineNormalize_C,standardBinaryAffineNormalize_X0,standardBinaryAffineNormalize_X1]
          _ = (C D b*C D a)*X D 1-(C D b*C D c+C D d)*X D 0 := by ring
          _ = _ := by rw [← map_mul, ← map_mul, ← map_add,hb,hd,map_one,map_zero,one_mul,zero_mul,sub_zero]
  exact RingHom.congr_fun h

private theorem normalize_right (a : Dˣ) (c : D) :
    Function.RightInverse (standardBinaryAffineNormalizeGraded D (↑(a⁻¹) : D) (-(↑(a⁻¹) : D)*c))
      (standardBinaryAffineNormalizeGraded D (a : D) c) :=
  normalize_comp_inverse D _ _ _ _ (Units.inv_mul a)
    (by rw [neg_mul,add_neg_cancel])

private theorem normalize_left (a : Dˣ) (c : D) :
    Function.LeftInverse (standardBinaryAffineNormalizeGraded D (↑(a⁻¹) : D) (-(↑(a⁻¹) : D)*c))
      (standardBinaryAffineNormalizeGraded D (a : D) c) :=
  normalize_comp_inverse D _ _ _ _ (Units.mul_inv a)
    (by rw [neg_mul,mul_neg,← mul_assoc,Units.mul_inv,one_mul,neg_add_cancel])

def standardBinaryAffineNormalizeIso (a : Dˣ) (c : D) : Proj (G D) ≅ Proj (G D) :=
  Proj.mapIso _ _ (normalize_right D a c) (normalize_left D a c)

theorem standardBinaryAffineNormalizeIso_preimage (a : Dˣ) (c : D) :
    (standardBinaryAffineNormalizeIso D a c).hom ⁻¹ᵁ Proj.basicOpen (G D) (X D 0) =
      Proj.basicOpen (G D) (X D 0) ∧
    (standardBinaryAffineNormalizeIso D a c).hom ⁻¹ᵁ Proj.basicOpen (G D) (X D 1) =
      Proj.basicOpen (G D) (C D (a : D)*X D 1-C D c*X D 0) := by
  let E := standardBinaryAffineNormalizeGraded D (a : D) c
  let hE := HomogeneousIdeal.irrelevant_le_map_of_surjective E (normalize_right D a c).surjective
  change (Proj.map E hE) ⁻¹ᵁ _ = _ ∧ (Proj.map E hE) ⁻¹ᵁ _ = _
  exact ⟨(Proj.map_preimage_basicOpen E hE _).trans
      (congrArg (Proj.basicOpen (G D)) (standardBinaryAffineNormalize_X0 D (a : D) c)),
    (Proj.map_preimage_basicOpen E hE _).trans
      (congrArg (Proj.basicOpen (G D)) (standardBinaryAffineNormalize_X1 D (a : D) c))⟩

theorem standardBinaryAffineNormalizeIso_over_coefficient (a : Dˣ) (c : D) :
    (standardBinaryAffineNormalizeIso D a c).hom ≫ standardBinaryProjection D =
      standardBinaryProjection D := by
  let E := standardBinaryAffineNormalizeGraded D (a : D) c
  let hE := HomogeneousIdeal.irrelevant_le_map_of_surjective E (normalize_right D a c).surjective
  change Proj.map E hE ≫ Proj.toSpecCoeff (G D) = Proj.toSpecCoeff (G D)
  apply Proj.map_toSpecCoeff
  intro d
  apply Subtype.ext
  exact standardBinaryAffineNormalize_C D (a : D) c d

end EPIPaperI.CobleSecondBlowupChart
