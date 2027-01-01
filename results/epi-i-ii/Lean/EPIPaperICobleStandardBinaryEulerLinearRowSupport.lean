import EPIPaperICobleStandardBinaryEulerAxisGradedRows

/-! Native Euler axes after the actual affine normalizer, with explicit
linear row coefficients. The determinant unit a prevents either
reduced coordinate row from being zero on a nonempty centre. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K D : Type u) [Field K] [CommRing D] [Algebra K D]
private abbrev G (R : Type u) [CommRing R] := MvPolynomial.homogeneousSubmodule (Fin 2) R
private abbrev X (R : Type u) [CommRing R] (i : Fin 2) : MvPolynomial (Fin 2) R := MvPolynomial.X i
private abbrev V (R : Type u) [CommRing R] (i : Fin 2) := Proj.basicOpen (G R) (X R i)
private abbrev L (a b : D) : MvPolynomial (Fin 2) D :=
  MvPolynomial.C a*X D 1+MvPolynomial.C b*X D 0

theorem actual_standardBinaryFiniteAxis_linear_row_preimages (a : Dˣ) (c δ : D) :
    let F := (standardBinaryAffineNormalizeIso D a c).hom ≫
      (standardBinaryEulerChangeIso D δ).hom ≫ standardBinaryScalarProjection K D
    F ⁻¹ᵁ V K 0 = Proj.basicOpen (G D) (L D (a : D) (-c)) ∧
    F ⁻¹ᵁ V K 1 = Proj.basicOpen (G D) (L D (δ*(a : D)) (1-δ*c)) := by
  let T := standardBinaryFiniteAxisGradedMap K D (a : D) c δ
  obtain ⟨hT,hF⟩ := standardBinaryFiniteAxisGradedMap_actual_proj K D a c δ
  obtain ⟨h₀,h₁⟩ := standardBinaryFiniteAxisGradedMap_rows K D (a : D) c δ
  have he₀ : T (X K 0) = L D (a : D) (-c) := h₀.trans (by
    simp only [L,X,map_neg]
    ring)
  have he₁ : T (X K 1) = L D (δ*(a : D)) (1-δ*c) := h₁.trans (by
    simp only [L,X,map_sub,map_mul,map_one]
    ring)
  exact ⟨(congrArg (fun f => f ⁻¹ᵁ V K 0) hF.symm).trans
    ((Proj.map_preimage_basicOpen T hT _).trans (congrArg (Proj.basicOpen (G D)) he₀)),
    (congrArg (fun f => f ⁻¹ᵁ V K 1) hF.symm).trans
    ((Proj.map_preimage_basicOpen T hT _).trans (congrArg (Proj.basicOpen (G D)) he₁))⟩

theorem actual_standardBinaryReciprocalAxis_linear_row_preimages (a : Dˣ) (c δ : D) :
    let F := (standardBinaryAffineNormalizeIso D a c).hom ≫
      (standardBinaryEulerInfinityChangeIso D δ).hom ≫ standardBinaryScalarProjection K D
    F ⁻¹ᵁ V K 0 = Proj.basicOpen (G D) (L D (δ*(a : D)) (-1-δ*c)) ∧
    F ⁻¹ᵁ V K 1 = Proj.basicOpen (G D) (L D (a : D) (-c)) := by
  let T := standardBinaryReciprocalAxisGradedMap K D (a : D) c δ
  obtain ⟨hT,hF⟩ := standardBinaryReciprocalAxisGradedMap_actual_proj K D a c δ
  obtain ⟨h₀,h₁⟩ := standardBinaryReciprocalAxisGradedMap_rows K D (a : D) c δ
  have he₀ : T (X K 0) = L D (δ*(a : D)) (-1-δ*c) := h₀.trans (by
    simp only [L,X,map_sub,map_mul,map_neg,map_one]
    ring)
  have he₁ : T (X K 1) = L D (a : D) (-c) := h₁.trans (by
    simp only [L,X,map_neg]
    ring)
  exact ⟨(congrArg (fun f => f ⁻¹ᵁ V K 0) hF.symm).trans
    ((Proj.map_preimage_basicOpen T hT _).trans (congrArg (Proj.basicOpen (G D)) he₀)),
    (congrArg (fun f => f ⁻¹ᵁ V K 1) hF.symm).trans
    ((Proj.map_preimage_basicOpen T hT _).trans (congrArg (Proj.basicOpen (G D)) he₁))⟩

theorem actual_native_Euler_normalized_rows_nonzero [Nontrivial D] (a : Dˣ) (c δ : D) :
    ((a : D) ≠ 0 ∨ -c ≠ 0) ∧
    (δ*(a : D) ≠ 0 ∨ 1-δ*c ≠ 0) ∧
    (δ*(a : D) ≠ 0 ∨ -1-δ*c ≠ 0) := by
  have ha : (a : D) ≠ 0 := a.ne_zero
  refine ⟨Or.inl ha, ?_, ?_⟩
  · by_cases h : δ*(a : D) = 0
    · have hd : δ = 0 := a.isUnit.mul_right_cancel (h.trans (zero_mul _).symm)
      exact Or.inr (by simpa only [hd,zero_mul,sub_zero] using (one_ne_zero : (1 : D) ≠ 0))
    · exact Or.inl h
  · by_cases h : δ*(a : D) = 0
    · have hd : δ = 0 := a.isUnit.mul_right_cancel (h.trans (zero_mul _).symm)
      exact Or.inr (by simpa only [hd,zero_mul,sub_zero] using (neg_ne_zero.mpr one_ne_zero : (-1 : D) ≠ 0))
    · exact Or.inl h

end EPIPaperI.CobleSecondBlowupChart
