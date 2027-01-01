import EPIPaperICobleStandardBinaryChartPointMap
import EPIPaperICobleStandardBinaryEulerAxisGradedRows

/-! Comparison of finite and reciprocal Euler maps on one actual
localized τ-chart, allowing the two first-affine centre coefficient
rings to differ. The common row scale is an actual y² unit, not just
a condition of equality of projective points. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K D : Type u) [Field K] [CommRing D] [Algebra K D]
variable {R : Type u} [CommRing R]
private abbrev H := standardBinaryChartRing D 0
private abbrev X (i : Fin 2) : MvPolynomial (Fin 2) K := MvPolynomial.X i
private abbrev N (a c : D) : MvPolynomial (Fin 2) D :=
  MvPolynomial.C a*MvPolynomial.X 1-MvPolynomial.C c*MvPolynomial.X 0
private abbrev w (k : H D→+*R) (a c : D) :=
  k (algebraMap D (H D) a)*k (TauCeti.MvPolynomial.awayXRatio (R := D) 0 1)-
    k (algebraMap D (H D) c)
private abbrev δR (k : H D→+*R) (δ : D) := k (algebraMap D (H D) δ)
private abbrev η (k : H D→+*R) := standardBinaryChartZeroPointCoordinates D k
private abbrev φ₀ (k : H D→+*R) (a c δ : D) :=
  (η D k).comp (standardBinaryFiniteAxisGradedMap K D a c δ).toRingHom
private abbrev φ₁ (k : H D→+*R) (a c δ : D) :=
  (η D k).comp (standardBinaryReciprocalAxisGradedMap K D a c δ).toRingHom

private theorem point_N (k : H D→+*R) (a c : D) : η D k (N D a c)=w D k a c := by
  change η D k (MvPolynomial.C a*MvPolynomial.X 1-MvPolynomial.C c*MvPolynomial.X 0)=_
  rw [map_sub,map_mul,map_mul,standardBinaryChartZeroPointCoordinates_C,
    standardBinaryChartZeroPointCoordinates_C,standardBinaryChartZeroPointCoordinates_X,
    standardBinaryChartZeroPointCoordinates_X0,mul_one]

theorem standardBinaryFiniteAxisPoint_rows (k : H D→+*R) (a c δ : D) :
    φ₀ K D k a c δ (X K 0)=w D k a c ∧
    φ₀ K D k a c δ (X K 1)=1+δR D k δ*w D k a c := by
  obtain ⟨h₀,h₁⟩ := standardBinaryFiniteAxisGradedMap_rows K D a c δ
  constructor
  · change η D k (standardBinaryFiniteAxisGradedMap K D a c δ (X K 0))=_
    exact (congrArg (η D k) h₀).trans (point_N D k a c)
  · change η D k (standardBinaryFiniteAxisGradedMap K D a c δ (X K 1))=_
    rw [h₁,map_add,map_mul,standardBinaryChartZeroPointCoordinates_X0,
      standardBinaryChartZeroPointCoordinates_C,point_N]

theorem standardBinaryReciprocalAxisPoint_rows (k : H D→+*R) (a c δ : D) :
    φ₁ K D k a c δ (X K 0)=δR D k δ*w D k a c-1 ∧
    φ₁ K D k a c δ (X K 1)=w D k a c := by
  obtain ⟨h₀,h₁⟩ := standardBinaryReciprocalAxisGradedMap_rows K D a c δ
  constructor
  · change η D k (standardBinaryReciprocalAxisGradedMap K D a c δ (X K 0))=_
    rw [h₀,map_sub,map_mul,standardBinaryChartZeroPointCoordinates_C,
      standardBinaryChartZeroPointCoordinates_X0,point_N]
  · change η D k (standardBinaryReciprocalAxisGradedMap K D a c δ (X K 1))=_
    exact (congrArg (η D k) h₁).trans (point_N D k a c)

theorem standardBinaryAxisPoint_constants (k : H D→+*R) (a c δ : D) (d : K) :
    φ₀ K D k a c δ (MvPolynomial.C d)=δR D k (algebraMap K D d) ∧
    φ₁ K D k a c δ (MvPolynomial.C d)=δR D k (algebraMap K D d) := by
  obtain ⟨h₀,h₁⟩ := standardBinaryAxisGradedMap_constants K D a c δ d
  constructor
  · change η D k (standardBinaryFiniteAxisGradedMap K D a c δ (MvPolynomial.C d))=_
    exact (congrArg (η D k) h₀).trans (standardBinaryChartZeroPointCoordinates_C D k _)
  · change η D k (standardBinaryReciprocalAxisGradedMap K D a c δ (MvPolynomial.C d))=_
    exact (congrArg (η D k) h₁).trans (standardBinaryChartZeroPointCoordinates_C D k _)

variable (D' : Type u) [CommRing D'] [Algebra K D']
theorem standardBinaryEulerPoints_agree_of_true_common_rows
    (k₀ : H D→+*R) (k₁ : H D'→+*R)
    (a₀ : Dˣ) (a₁ : D'ˣ) (c₀ δ₀ : D) (c₁ δ₁ : D') (u : Rˣ)
    (hC : ∀ k : K, δR D' k₁ (algebraMap K D' k)=δR D k₀ (algebraMap K D k))
    (hW : IsUnit (w D k₀ (a₀ : D) c₀))
    (hL : δR D' k₁ δ₁*w D' k₁ (a₁ : D') c₁-1=(u : R)*w D k₀ (a₀ : D) c₀)
    (hM : w D' k₁ (a₁ : D') c₁=(u : R)*(1+δR D k₀ δ₀*w D k₀ (a₀ : D) c₀)) :
    Spec.map (CommRingCat.ofHom k₀)≫standardBinaryChartArrow D 0≫
      (standardBinaryAffineNormalizeIso D a₀ c₀).hom≫(standardBinaryEulerChangeIso D δ₀).hom≫
        standardBinaryScalarProjection K D =
    Spec.map (CommRingCat.ofHom k₁)≫standardBinaryChartArrow D' 0≫
      (standardBinaryAffineNormalizeIso D' a₁ c₁).hom≫(standardBinaryEulerInfinityChangeIso D' δ₁).hom≫
        standardBinaryScalarProjection K D' := by
  let F₀ := standardBinaryFiniteAxisGradedMap K D (a₀ : D) c₀ δ₀
  let F₁ := standardBinaryReciprocalAxisGradedMap K D' (a₁ : D') c₁ δ₁
  let P₀ := φ₀ K D k₀ (a₀ : D) c₀ δ₀
  let P₁ := φ₁ K D' k₁ (a₁ : D') c₁ δ₁
  obtain ⟨h₀,hp₀⟩ := standardBinaryFiniteAxisGradedMap_actual_proj K D a₀ c₀ δ₀
  obtain ⟨h₁,hp₁⟩ := standardBinaryReciprocalAxisGradedMap_actual_proj K D' a₁ c₁ δ₁
  obtain ⟨hf₀,hf₁⟩ := standardBinaryFiniteAxisPoint_rows K D k₀ (a₀ : D) c₀ δ₀
  obtain ⟨hg₀,hg₁⟩ := standardBinaryReciprocalAxisPoint_rows K D' k₁ (a₁ : D') c₁ δ₁
  have hP₀ : IsUnit (P₀ (X K 0)) := (congrArg IsUnit hf₀).mpr hW
  have hP₁ : IsUnit (P₁ (X K 0)) := (congrArg IsUnit (hg₀.trans hL)).mpr (u.isUnit.mul hW)
  have hscale₀ : P₁ (X K 0)=(u : R)*P₀ (X K 0) :=
    (hg₀.trans hL).trans (congrArg (fun z => (u : R)*z) hf₀.symm)
  have hscale₁ : P₁ (X K 1)=(u : R)*P₀ (X K 1) :=
    (hg₁.trans hM).trans (congrArg (fun z => (u : R)*z) hf₁.symm)
  have hconstants (d : K) : P₁ (MvPolynomial.C d)=P₀ (MvPolynomial.C d) :=
    (standardBinaryAxisPoint_constants K D' k₁ (a₁ : D') c₁ δ₁ d).2.trans
      ((hC d).trans (standardBinaryAxisPoint_constants K D k₀ (a₀ : D) c₀ δ₀ d).1.symm)
  rw [← hp₀,← hp₁]
  have hm₀ := standardBinaryChartZeroPoint_map D K F₀ h₀ k₀ hP₀
  have hm₁ := standardBinaryChartZeroPoint_map D' K F₁ h₁ k₁ hP₁
  exact hm₀.trans ((standardBinaryPointZero_common_scale K P₀ P₁ hP₀ hP₁ u hconstants hscale₀ hscale₁).trans hm₁.symm)


theorem standardBinaryFinitePoints_agree_of_true_same_rows
    (k₀ : H D→+*R) (k₁ : H D'→+*R)
    (a₀ : Dˣ) (a₁ : D'ˣ) (c₀ δ₀ : D) (c₁ δ₁ : D')
    (hC : ∀ k : K, δR D' k₁ (algebraMap K D' k)=δR D k₀ (algebraMap K D k))
    (hW : IsUnit (w D k₀ (a₀ : D) c₀))
    (hw : w D' k₁ (a₁ : D') c₁=w D k₀ (a₀ : D) c₀)
    (hd : δR D' k₁ δ₁=δR D k₀ δ₀) :
    Spec.map (CommRingCat.ofHom k₀)≫standardBinaryChartArrow D 0≫
      (standardBinaryAffineNormalizeIso D a₀ c₀).hom≫(standardBinaryEulerChangeIso D δ₀).hom≫
        standardBinaryScalarProjection K D =
    Spec.map (CommRingCat.ofHom k₁)≫standardBinaryChartArrow D' 0≫
      (standardBinaryAffineNormalizeIso D' a₁ c₁).hom≫(standardBinaryEulerChangeIso D' δ₁).hom≫
        standardBinaryScalarProjection K D' := by
  let F₀ := standardBinaryFiniteAxisGradedMap K D (a₀ : D) c₀ δ₀
  let F₁ := standardBinaryFiniteAxisGradedMap K D' (a₁ : D') c₁ δ₁
  let P₀ := φ₀ K D k₀ (a₀ : D) c₀ δ₀
  let P₁ := φ₀ K D' k₁ (a₁ : D') c₁ δ₁
  obtain ⟨h₀,hp₀⟩ := standardBinaryFiniteAxisGradedMap_actual_proj K D a₀ c₀ δ₀
  obtain ⟨h₁,hp₁⟩ := standardBinaryFiniteAxisGradedMap_actual_proj K D' a₁ c₁ δ₁
  obtain ⟨hf₀,hf₁⟩ := standardBinaryFiniteAxisPoint_rows K D k₀ (a₀ : D) c₀ δ₀
  obtain ⟨hg₀,hg₁⟩ := standardBinaryFiniteAxisPoint_rows K D' k₁ (a₁ : D') c₁ δ₁
  have hP₀ : IsUnit (P₀ (X K 0)) := (congrArg IsUnit hf₀).mpr hW
  have hP₁ : IsUnit (P₁ (X K 0)) := (congrArg IsUnit (hg₀.trans hw)).mpr hW
  have hscale₀ : P₁ (X K 0)=((1 : Rˣ) : R)*P₀ (X K 0) :=
    (hg₀.trans hw).trans (hf₀.symm.trans (one_mul _).symm)
  have hscale₁ : P₁ (X K 1)=((1 : Rˣ) : R)*P₀ (X K 1) :=
    hg₁.trans ((congrArg (fun z => 1+z) (congrArg₂ (· * ·) hd hw)).trans
      (hf₁.symm.trans (one_mul _).symm))
  have hconstants (d : K) : P₁ (MvPolynomial.C d)=P₀ (MvPolynomial.C d) :=
    (standardBinaryAxisPoint_constants K D' k₁ (a₁ : D') c₁ δ₁ d).1.trans
      ((hC d).trans (standardBinaryAxisPoint_constants K D k₀ (a₀ : D) c₀ δ₀ d).1.symm)
  rw [← hp₀,← hp₁]
  have hm₀ := standardBinaryChartZeroPoint_map D K F₀ h₀ k₀ hP₀
  have hm₁ := standardBinaryChartZeroPoint_map D' K F₁ h₁ k₁ hP₁
  exact hm₀.trans ((standardBinaryPointZero_common_scale K P₀ P₁ hP₀ hP₁ 1 hconstants hscale₀ hscale₁).trans hm₁.symm)

end EPIPaperI.CobleSecondBlowupChart
