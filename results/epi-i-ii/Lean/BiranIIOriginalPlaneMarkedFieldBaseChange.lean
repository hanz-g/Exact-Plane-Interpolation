import EPIActualPolynomialProjectiveBaseChange
import EPIPaperIActualX1FiniteRosterOffMark
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Exact original affine-coordinate labels under extension of the
coefficient field. The original chart map D_+(X₀) and its actual
parameterization commute with the literal graded coefficient map,
so the pulled mark is precisely [1:a:b] with its original labels
mapped by the field embedding. -/
namespace BiranII.OriginalPlaneMarkedFieldBaseChange
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open EPI.ActualPolynomialProjectiveBaseChange
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k L : Type u) [Field k] [Field L] [Algebra k L]
attribute [local instance] MvPolynomial.gradedAlgebra
private abbrev m₂ : Poly₂ k →+* Poly₂ L :=
  MvPolynomial.map (algebraMap k L)
private abbrev F := nativePolynomialProjectiveScalarGradedMap (Fin 3) k L

private theorem original_coordinateEvaluation_scalar :
    (coordinateEvaluation L).comp (F k L).toRingHom =
      (m₂ k L).comp (coordinateEvaluation k) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change coordinateEvaluation L (MvPolynomial.map (algebraMap k L) (MvPolynomial.C r)) =
      m₂ k L (coordinateEvaluation k (MvPolynomial.C r))
    simp only [MvPolynomial.map_C, coordinateEvaluation, MvPolynomial.eval₂Hom_C]
  · intro i
    change coordinateEvaluation L (MvPolynomial.map (algebraMap k L) (MvPolynomial.X i)) =
      m₂ k L (coordinateEvaluation k (MvPolynomial.X i))
    rw [MvPolynomial.map_X]
    simp only [coordinateEvaluation,MvPolynomial.eval₂Hom_X']
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero,map_one]
    · simp only [Fin.cases_succ,MvPolynomial.map_X]

private theorem liftCongr {T B : Type u} [Field T] [CommRing B] {x : Poly₃ T}
    {f g : Poly₃ T →+* B} (h : f = g) (hf : IsUnit (f x)) (hg : IsUnit (g x)) :
    Away.lift (grade T) f hf = Away.lift (grade T) g hg := by
  subst g
  rfl

theorem actual_original_Xzero_scalar_parameterization :
    parameterization L ≫ nativePolynomialProjectiveScalarProjection (Fin 3) k L =
      Spec.map (CommRingCat.ofHom (m₂ k L)) ≫ parameterization k := by
  let dL := coordinateEvaluation L
  let dk := coordinateEvaluation k
  have hX : F k L (planeX₀ k) = planeX₀ L := MvPolynomial.map_X _ _
  have hxL : dL (planeX₀ L) = 1 := by
    simp only [dL,planeX₀,coordinateEvaluation,MvPolynomial.eval₂Hom_X',Fin.cases_zero]
  have hxk : dk (planeX₀ k) = 1 := by
    simp only [dk,planeX₀,coordinateEvaluation,MvPolynomial.eval₂Hom_X',Fin.cases_zero]
  let hL : IsUnit (dL (planeX₀ L)) := hxL.symm ▸ isUnit_one
  let hk : IsUnit (dk (planeX₀ k)) := hxk.symm ▸ isUnit_one
  let hF : IsUnit ((dL.comp (F k L).toRingHom) (planeX₀ k)) :=
    (congrArg dL hX).symm ▸ hL
  have hCut : Away.lift (grade k) (dL.comp (F k L).toRingHom) hF =
      (m₂ k L).comp (dehomogenize k) := by
    exact (liftCongr (original_coordinateEvaluation_scalar k L) hF (hk.map (m₂ k L))).trans
      (RingHom.comp_homogeneousLocalizationAwayLift (𝒜 := grade k) (m₂ k L) dk hk).symm
  let a := Proj.awayι (grade k) (planeX₀ k) (planeX₀_degree k) Nat.zero_lt_one
  let hIr := native_polynomial_projective_scalar_relevant (Fin 3) k L
  calc
    _ = Spec.map (CommRingCat.ofHom (Away.lift (grade L) dL hL)) ≫
        Proj.awayι (grade L) (planeX₀ L) (planeX₀_degree L) Nat.zero_lt_one ≫
        Proj.map (F k L) hIr := Category.assoc _ _ _
    _ = Spec.map (CommRingCat.ofHom (Away.lift (grade k) (dL.comp (F k L).toRingHom) hF)) ≫ a :=
      Proj.SpecMap_awayLift_awayι_comp_map (F k L) hIr (planeX₀_degree k)
        Nat.zero_lt_one (planeX₀_degree L) hX dL hL hF
    _ = Spec.map (CommRingCat.ofHom ((m₂ k L).comp (dehomogenize k))) ≫ a :=
      congrArg (fun f : chartRing k →+* Poly₂ L => Spec.map (CommRingCat.ofHom f) ≫ a) hCut
    _ = _ := by
      change Spec.map (CommRingCat.ofHom ((m₂ k L).comp (dehomogenize k))) ≫ a =
        Spec.map (CommRingCat.ofHom (m₂ k L)) ≫ Spec.map (CommRingCat.ofHom (dehomogenize k)) ≫ a
      rw [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]

private theorem original_pointEval_scalar (x y : k) :
    (pointEval (algebraMap k L x) (algebraMap k L y)).toRingHom.comp (m₂ k L) =
      (algebraMap k L).comp (pointEval x y).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change pointEval (algebraMap k L x) (algebraMap k L y)
      (MvPolynomial.map (algebraMap k L) (MvPolynomial.C r)) =
        algebraMap k L (pointEval x y (MvPolynomial.C r))
    rw [MvPolynomial.map_C]
    simp [pointEval]
  · intro i
    change pointEval (algebraMap k L x) (algebraMap k L y)
      (MvPolynomial.map (algebraMap k L) (MvPolynomial.X i)) =
        algebraMap k L (pointEval x y (MvPolynomial.X i))
    rw [MvPolynomial.map_X]
    simp only [pointEval,MvPolynomial.aeval_X]
    by_cases h : i = 0
    · simp [h]
    · simp [h]

theorem actual_original_pointXzero_scalar_projection (x y : k) :
    originalPointX₀ (algebraMap k L x) (algebraMap k L y) ≫
      nativePolynomialProjectiveScalarProjection (Fin 3) k L =
    Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫ originalPointX₀ x y := by
  let a := affineSpecAt (algebraMap k L x) (algebraMap k L y)
  let b := affineSpecAt x y
  let c := Spec.map (CommRingCat.ofHom (m₂ k L))
  let t := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have hc : a ≫ c = t ≫ b := by
    change Spec.map (CommRingCat.ofHom (pointEval (algebraMap k L x) (algebraMap k L y)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (m₂ k L)) =
      Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫
      Spec.map (CommRingCat.ofHom (pointEval x y).toRingHom)
    rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,
      original_pointEval_scalar k L x y]
  change (a ≫ parameterization L) ≫ nativePolynomialProjectiveScalarProjection (Fin 3) k L =
    t ≫ b ≫ parameterization k
  calc
    _ = a ≫ (parameterization L ≫ nativePolynomialProjectiveScalarProjection (Fin 3) k L) :=
      Category.assoc _ _ _
    _ = a ≫ c ≫ parameterization k :=
      congrArg (fun f => a ≫ f) (actual_original_Xzero_scalar_parameterization k L)
    _ = (a ≫ c) ≫ parameterization k := (Category.assoc _ _ _).symm
    _ = (t ≫ b) ≫ parameterization k := congrArg (fun f => f ≫ parameterization k) hc
    _ = _ := Category.assoc _ _ _

end
end BiranII.OriginalPlaneMarkedFieldBaseChange
