import EPIPaperICobleStandardBinaryPolynomialProduct
import EPIPaperICobleStandardBinaryTranslatedReciprocalChange
import EPIPaperICobleStandardBinaryChartMorphismsExt

/-! The actual P¹ automorphism [X:Z]↦[X+Z:−Z], read on
the original finite chart as y ↦ −(y+1). It preserves K and needs no
new affine chart ring. Its sign disappears when composing with the
literal square map. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 2) K
private abbrev X (i : Fin 2) : MvPolynomial (Fin 2) K := MvPolynomial.X i
private theorem det : (1:K)*(-1)-1*0= -1 := by ring

def standardBinaryTranslatedBaseReflection : standardBinaryProj K ≅ standardBinaryProj K :=
  standardBinaryDetNegOneChangeIso K 1 1 0 (-1) (det K)

def standardBinaryTranslatedBaseReflectionPolynomial : K[X] →+* K[X] :=
  Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X-1)

theorem standardBinaryTranslatedBaseReflection_over :
    (standardBinaryTranslatedBaseReflection K).hom≫standardBinaryProjection K=standardBinaryProjection K :=
  standardBinaryDetNegOneChangeIso_over_coefficient K 1 1 0 (-1) (det K)

private abbrev E := standardBinaryLinearPairGraded K 1 1 0 (-1)
private abbrev η := standardBinaryDehomEval K (1 : Fin 2)
private abbrev φ := (η K).comp (E K).toRingHom

private theorem reflection_X0 : φ K (X K 0)=Polynomial.X+1 := by
  have h₀ : η K (X K 0)=Polynomial.X :=
    (MvPolynomial.eval₂Hom_X' _ _ _).trans (ite_eq_right (by decide))
  have h₁ : η K (X K 1)=1 := standardBinaryDehomEval_self K 1
  have hC (c : K) : η K (MvPolynomial.C c)=Polynomial.C c :=
    MvPolynomial.eval₂Hom_C _ _ _
  change η K (E K (X K 0))=_
  rw [standardBinaryLinearPairGraded_X0,map_add,map_mul,map_mul,h₀,h₁,hC,map_one,one_mul,one_mul]

private theorem reflection_X1 : φ K (X K 1)= -1 := by
  have h₀ : η K (X K 0)=Polynomial.X :=
    (MvPolynomial.eval₂Hom_X' _ _ _).trans (ite_eq_right (by decide))
  have h₁ : η K (X K 1)=1 := standardBinaryDehomEval_self K 1
  have hC (c : K) : η K (MvPolynomial.C c)=Polynomial.C c :=
    MvPolynomial.eval₂Hom_C _ _ _
  change η K (E K (X K 1))=_
  rw [standardBinaryLinearPairGraded_X1,map_add,map_mul,map_mul,hC,hC,h₀,h₁,map_zero,
    zero_mul,zero_add,map_neg,map_one,mul_one]

private theorem reflection_const (c : K) : φ K (MvPolynomial.C c)=Polynomial.C c := by
  change η K (E K (MvPolynomial.C c))=_
  rw [standardBinaryLinearPairGraded_C]
  exact MvPolynomial.eval₂Hom_C _ _ _

private theorem reflection_lift (h : IsUnit (φ K (X K 1))) :
    Away.lift (G K) (φ K) h =
      (standardBinaryTranslatedBaseReflectionPolynomial K).comp (standardBinaryDehom K 1) := by
  let u := h.unit
  have hu : (u : K[X])= -1 := h.unit_spec.trans (reflection_X1 K)
  have hmul : (↑(u⁻¹) : K[X])*(-1)=1 :=
    (congrArg (fun z => (↑(u⁻¹) : K[X])*z) hu).symm.trans (Units.inv_mul u)
  have hinv : (↑(u⁻¹) : K[X])= -1 := by
    calc
      _ = -((↑(u⁻¹) : K[X])*(-1)) := by ring
      _ = _ := congrArg Neg.neg hmul
  let k := standardBinaryTranslatedBaseReflectionPolynomial K
  apply standardBinaryChart_ringHom_ext K (K[X]) 1
  · intro c
    rw [← Away.mk_zero_eq_algebraMap (𝒜 := G K) (standardBinaryVar_mem K 1) c,Away.lift_mk,pow_zero]
    have hr : (k.comp (standardBinaryDehom K 1)) (algebraMap K (standardBinaryChartRing K 1) c)=Polynomial.C c :=
      (congrArg k (standardBinaryDehom_coeff K 1 c)).trans (Polynomial.eval₂_C _ _)
    rw [← Away.mk_zero_eq_algebraMap (𝒜 := G K) (standardBinaryVar_mem K 1) c] at hr
    simp only [inv_one,Units.val_one,mul_one]
    exact (reflection_const K c).trans hr.symm
  · rw [TauCeti.MvPolynomial.awayXRatio_def,Away.lift_mk,pow_one]
    change φ K (X K 0)*(↑(u⁻¹) : K[X])=(k.comp (standardBinaryDehom K 1))
      (TauCeti.MvPolynomial.awayXRatio (R := K) 1 0)
    have hh : (k.comp (standardBinaryDehom K 1)) (TauCeti.MvPolynomial.awayXRatio (R := K) 1 0)=
        -Polynomial.X-1 :=
      (congrArg k (standardBinaryDehom_rev K 1)).trans (Polynomial.eval₂_X _ _)
    rw [reflection_X0,hinv,hh]
    ring

theorem standardBinaryTranslatedBaseReflection_polynomial_chart :
    standardBinaryPolynomialChartArrow K 1≫(standardBinaryTranslatedBaseReflection K).hom =
      Spec.map (CommRingCat.ofHom (standardBinaryTranslatedBaseReflectionPolynomial K))≫
        standardBinaryPolynomialChartArrow K 1 := by
  obtain ⟨hE,hProj⟩ : ∃ hE : HomogeneousIdeal.irrelevant (G K)≤(HomogeneousIdeal.irrelevant (G K)).map (E K),
      Proj.map (E K) hE=(standardBinaryTranslatedBaseReflection K).hom := by
    change ∃ hE, Proj.map (E K) hE=Proj.map (E K) _
    exact ⟨_,rfl⟩
  let hη : IsUnit (η K (X K 1)) := standardBinaryDehomEval_self K 1 ▸ isUnit_one
  let hφ : IsUnit (η K (E K (X K 1))) := (reflection_X1 K).symm ▸ (isUnit_one.neg)
  let a := Proj.awayι (G K) (X K 1) (standardBinaryVar_mem K 1) Nat.one_pos
  let b := Proj.awayι (G K) (E K (X K 1)) (GradedRingHom.map_mem (E K) (standardBinaryVar_mem K 1)) Nat.one_pos
  have he : Spec.map (CommRingCat.ofHom (Away.lift (G K) (η K) hη))≫a =
      Spec.map (CommRingCat.ofHom (Away.lift (G K) (η K) hφ))≫b :=
    Proj.SpecMap_awayLift_awayι_eq (η K) (standardBinaryVar_mem K 1) Nat.one_pos
      (GradedRingHom.map_mem (E K) (standardBinaryVar_mem K 1)) Nat.one_pos hη hφ
  have hc := Proj.SpecMap_awayLift_awayι_comp_map (E K) hE (standardBinaryVar_mem K 1) Nat.one_pos
    (GradedRingHom.map_mem (E K) (standardBinaryVar_mem K 1)) rfl (η K) hφ hφ
  change (Spec.map (CommRingCat.ofHom (Away.lift (G K) (η K) hη))≫a)≫
      (standardBinaryTranslatedBaseReflection K).hom=_
  calc
    _ = (Spec.map (CommRingCat.ofHom (Away.lift (G K) (η K) hφ))≫b)≫Proj.map (E K) hE :=
      congrArg₂ (·≫·) he hProj.symm
    _ = Spec.map (CommRingCat.ofHom (Away.lift (G K) (φ K) hφ))≫a :=
      (Category.assoc _ _ _).trans hc
    _ = Spec.map (CommRingCat.ofHom ((standardBinaryTranslatedBaseReflectionPolynomial K).comp
        (standardBinaryDehom K 1)))≫a :=
      congrArg (fun f => Spec.map (CommRingCat.ofHom f)≫a) (reflection_lift K hφ)
    _ = _ := (congrArg (·≫a) (Spec.map_comp (CommRingCat.ofHom (standardBinaryDehom K 1))
      (CommRingCat.ofHom (standardBinaryTranslatedBaseReflectionPolynomial K)))).trans (Category.assoc _ _ _)

end EPIPaperI.CobleSecondBlowupChart
