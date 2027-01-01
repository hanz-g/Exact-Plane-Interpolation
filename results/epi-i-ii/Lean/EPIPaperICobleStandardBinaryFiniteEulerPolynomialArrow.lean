import EPIPaperICobleStandardBinaryEulerChangeIso
import EPIPaperICobleStandardBinaryScalarProjection
import EPIPaperICobleStandardBinaryPolynomialProduct
import EPIPaperICobleStandardBinaryPointScale

/-! The literal finite Euler coordinate z=w+δ as an actual scheme arrow
out of D(X₁), not just the chart ratio on global functions. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K D : Type u) [Field K] [CommRing D] [Algebra K D]
private abbrev G (R : Type u) [CommRing R] := MvPolynomial.homogeneousSubmodule (Fin 2) R
private abbrev X (R : Type u) [CommRing R] (i : Fin 2) : MvPolynomial (Fin 2) R := MvPolynomial.X i
private abbrev F (δ : D) := (standardBinaryEulerGraded D δ).comp (standardBinaryScalarGradedMap K D)
private abbrev p := standardBinaryDehomEval D (1 : Fin 2)
def standardBinaryFiniteEulerPolynomialMap (δ : D) : K[X] →+* D[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (algebraMap K D)) (Polynomial.X+Polynomial.C δ)
private abbrev ξ (δ : D) := (p D).comp (F K D δ).toRingHom

private theorem finite_Euler_graded_X (δ : D) :
    F K D δ (X K 0)=X D 1 ∧ F K D δ (X K 1)=X D 0+MvPolynomial.C δ*X D 1 := by
  let z : Fin 2 → MvPolynomial (Fin 2) D := fun i => if i=0 then X D 1 else X D 0+MvPolynomial.C δ*X D 1
  have hX (i : Fin 2) : F K D δ (X K i)=z i := by
    change MvPolynomial.aeval z (MvPolynomial.map (algebraMap K D) (X K i))=_
    rw [MvPolynomial.map_X,MvPolynomial.aeval_X]
  exact ⟨(hX 0).trans rfl,(hX 1).trans rfl⟩

private theorem finite_Euler_point_rows (δ : D) :
    ξ K D δ (X K 0)=1 ∧ ξ K D δ (X K 1)=Polynomial.X+Polynomial.C δ ∧
    ∀ c : K, ξ K D δ (MvPolynomial.C c)=Polynomial.C (algebraMap K D c) := by
  let z : Fin 2 → MvPolynomial (Fin 2) D := fun i => if i=0 then X D 1 else X D 0+MvPolynomial.C δ*X D 1
  have hC (c : K) : F K D δ (MvPolynomial.C c)=MvPolynomial.C (algebraMap K D c) := by
    change MvPolynomial.aeval z (MvPolynomial.map (algebraMap K D) (MvPolynomial.C c))=_
    rw [MvPolynomial.map_C,MvPolynomial.aeval_C]
    exact DFunLike.congr_fun (MvPolynomial.algebraMap_eq D (Fin 2)) _
  have hP (c : D) : p D (MvPolynomial.C c)=Polynomial.C c := by
    change MvPolynomial.eval₂Hom Polynomial.C (standardBinaryDehomCoordinates D 1) (MvPolynomial.C c)=Polynomial.C c
    exact MvPolynomial.eval₂Hom_C _ _ _
  have h₀ : p D (X D 0)=Polynomial.X :=
    (MvPolynomial.eval₂Hom_X' _ _ _).trans (ite_eq_right (by decide))
  have h₁ : p D (X D 1)=1 := standardBinaryDehomEval_self D 1
  obtain ⟨hf₀,hf₁⟩ := finite_Euler_graded_X K D δ
  refine ⟨(congrArg (p D) hf₀).trans h₁,?_,?_⟩
  · change p D (F K D δ (X K 1))=_
    rw [hf₁,map_add,map_mul,h₀,h₁,hP,mul_one]
  · intro c
    change p D (F K D δ (MvPolynomial.C c))=_
    exact (congrArg (p D) (hC c)).trans (hP _ )

private theorem finite_Euler_lift (δ : D) :
    let φ := ξ K D δ
    let h : IsUnit (φ (X K 0)) := (finite_Euler_point_rows K D δ).1 ▸ isUnit_one
    Away.lift (G K) φ h =
      (standardBinaryFiniteEulerPolynomialMap K D δ).comp (standardBinaryDehom K 0) := by
  obtain ⟨h₀,h₁,hC⟩ := finite_Euler_point_rows K D δ
  let φ := ξ K D δ
  let b := Away.lift (G K) φ (h₀ ▸ isUnit_one)
  let k := standardBinaryFiniteEulerPolynomialMap K D δ
  have hc : b.comp (standardBinaryNormalize K 0).toRingHom=φ :=
    RingHom.lift_comp_aeval_awayXRatio φ 0 h₀
  apply standardBinaryChartZero_ringHom_ext K
  · intro c
    have hcc := RingHom.congr_fun hc (MvPolynomial.C c)
    change b (MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := K) 0) (MvPolynomial.C c))=φ (MvPolynomial.C c) at hcc
    rw [MvPolynomial.aeval_C] at hcc
    change b (algebraMap K (standardBinaryChartRing K 0) c)=k (standardBinaryDehom K 0 (algebraMap K (standardBinaryChartRing K 0) c))
    exact hcc.trans ((hC c).trans
      ((congrArg k (standardBinaryDehom_coeff K 0 c)).trans (Polynomial.eval₂_C _ _)).symm)
  · have hxx := RingHom.congr_fun hc (X K 1)
    change b (MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := K) 0) (X K 1))=φ (X K 1) at hxx
    rw [MvPolynomial.aeval_X] at hxx
    exact hxx.trans (h₁.trans
      ((congrArg k (standardBinaryDehom_rev K 0)).trans (Polynomial.eval₂_X _ _)).symm)

theorem standardBinaryFiniteEulerPolynomialChartArrow (δ : D) :
    standardBinaryPolynomialChartArrow D 1≫(standardBinaryEulerChangeIso D δ).hom≫
      standardBinaryScalarProjection K D =
      Spec.map (CommRingCat.ofHom (standardBinaryFiniteEulerPolynomialMap K D δ))≫
        standardBinaryPolynomialChartArrow K 0 := by
  let F₀ := F K D δ
  let φ := ξ K D δ
  let hU : IsUnit (φ (X K 0)) := (finite_Euler_point_rows K D δ).1 ▸ isUnit_one
  obtain ⟨hF,hProj⟩ : ∃ hF : HomogeneousIdeal.irrelevant (G D)≤
      (HomogeneousIdeal.irrelevant (G K)).map F₀,
      Proj.map F₀ hF=(standardBinaryEulerChangeIso D δ).hom≫standardBinaryScalarProjection K D := by
    change ∃ hF, Proj.map F₀ hF=Proj.map (standardBinaryEulerGraded D δ) _≫
      Proj.map (standardBinaryScalarGradedMap K D) _
    rw [← Proj.map_comp]
    exact ⟨_, rfl⟩
  have hSpec := Proj.SpecMap_awayLift_awayι_comp_map F₀ hF
    (standardBinaryVar_mem K 0) Nat.one_pos (standardBinaryVar_mem D 1)
    (finite_Euler_graded_X K D δ).1 (p D)
    (standardBinaryDehomEval_self D 1 ▸ isUnit_one) hU
  calc
    _ = standardBinaryPolynomialChartArrow D 1≫Proj.map F₀ hF :=
      congrArg (standardBinaryPolynomialChartArrow D 1≫·) hProj.symm
    _ = Spec.map (CommRingCat.ofHom (Away.lift (G K) φ hU))≫standardBinaryChartArrow K 0 := hSpec
    _ = Spec.map (CommRingCat.ofHom ((standardBinaryFiniteEulerPolynomialMap K D δ).comp
        (standardBinaryDehom K 0)))≫standardBinaryChartArrow K 0 :=
      congrArg (fun f => Spec.map (CommRingCat.ofHom f)≫standardBinaryChartArrow K 0) (finite_Euler_lift K D δ)
    _ = _ := (congrArg (·≫standardBinaryChartArrow K 0)
      (Spec.map_comp (CommRingCat.ofHom (standardBinaryDehom K 0))
        (CommRingCat.ofHom (standardBinaryFiniteEulerPolynomialMap K D δ)))).trans (Category.assoc _ _ _)

end EPIPaperI.CobleSecondBlowupChart
