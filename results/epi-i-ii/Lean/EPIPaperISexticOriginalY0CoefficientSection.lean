import EPIPaperISexticOriginalY0CoefficientRing
import EPIPaperISexticOriginalY0MarkedStalkTransport

/-! The independently proved original qY₀ open embedding is over the same
coefficient field. This is only the actual structure-map comparison. -/
noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

def originalY0CoefficientStructure :
    LiteralSexticQuotientProj K ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero (literalSexticQuotientPiece K) ≫
    Spec.map (CommRingCat.ofHom (originalY0GradeZeroCoefficients K))

theorem originalY0SpecInclusion_overCoeff :
    originalY0SpecInclusion K ≫ originalY0CoefficientStructure K =
      Spec.map (CommRingCat.ofHom (algebraMap K (AffineImageRing K))) := by
  let qg := literalSexticGradedQuotientHom K
  let y := planeY K 0
  let e := literalY0AffineImageToNamedChart K
  let v : Spec (CommRingCat.of (AffineImageRing K)) ⟶
      Spec (CommRingCat.of (LiteralY0NamedChart K)) :=
    Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  let η : Spec (CommRingCat.of (LiteralY0NamedChart K)) ⟶ LiteralSexticQuotientProj K :=
    Proj.awayι (literalSexticQuotientPiece K) (qg y)
      (qg.map_mem (planeY_grade K 0)) Nat.zero_lt_one
  let z₀ : literalSexticQuotientPiece K 0 →+* LiteralY0NamedChart K :=
    fromZeroRingHom (literalSexticQuotientPiece K) (Submonoid.powers (qg y))
  have hincl : originalY0SpecInclusion K = v ≫ η := by
    calc
      _ = (literalSexticQuotientY0ChartIso K).inv ≫ (literalSexticQuotientY0Open K).ι := rfl
      _ = (v ≫ (literalSexticQuotientY0Native K).inv) ≫ (literalSexticQuotientY0Open K).ι :=
        congrArg (fun z => z ≫ (literalSexticQuotientY0Open K).ι)
          (literalSexticQuotientY0ChartIso_inv K)
      _ = _ := Category.assoc _ _ _
  have hη : η ≫ Proj.toSpecZero (literalSexticQuotientPiece K) =
      Spec.map (CommRingCat.ofHom z₀) :=
    Proj.awayι_toSpecZero (literalSexticQuotientPiece K) (qg y)
      (qg.map_mem (planeY_grade K 0)) Nat.zero_lt_one
  have hbase : η ≫ originalY0CoefficientStructure K =
      Spec.map (CommRingCat.ofHom (originalY0NamedCoefficients K)) := by
    change η ≫ (Proj.toSpecZero (literalSexticQuotientPiece K) ≫
      Spec.map (CommRingCat.ofHom (originalY0GradeZeroCoefficients K))) = _
    rw [← Category.assoc, hη, ← Spec.map_comp]
    rfl
  calc
    _ = v ≫ (η ≫ originalY0CoefficientStructure K) := by rw [hincl, Category.assoc]
    _ = v ≫ Spec.map (CommRingCat.ofHom (originalY0NamedCoefficients K)) :=
      congrArg (fun f => v ≫ f) hbase
    _ = Spec.map (CommRingCat.ofHom (algebraMap K (AffineImageRing K))) := by
      change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (originalY0NamedCoefficients K)) = _
      rw [← Spec.map_comp]
      exact congrArg (fun f : K →+* AffineImageRing K => Spec.map (CommRingCat.ofHom f))
        (originalY0NamedCoefficients_inverse K)

end EPIPaperISexticProj.E0AlgebraicSpecialization
