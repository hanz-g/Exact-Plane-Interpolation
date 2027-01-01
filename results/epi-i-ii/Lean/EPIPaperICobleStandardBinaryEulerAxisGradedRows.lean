import EPIPaperICobleStandardBinaryAffineNormalize
import EPIPaperICobleStandardBinaryEulerChangeIso
import EPIPaperICobleStandardBinaryEulerInfinityChange
import EPIPaperICobleStandardBinaryScalarProjection

/-! Literal graded coordinate composites for the original finite and
reciprocal Euler maps. The two compositions read (w,1+δw) and
(δw−1,w), with w=a·(X₁/X₀)−c after normalization. Keep the whole true
Proj.map, allowing a later equality of actual points on common opens. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K D : Type u) [Field K] [CommRing D] [Algebra K D]
private abbrev A (L : Type u) [CommRing L] := MvPolynomial (Fin 2) L
private abbrev G (L : Type u) [CommRing L] := MvPolynomial.homogeneousSubmodule (Fin 2) L
private abbrev X (L : Type u) [CommRing L] (i : Fin 2) : A L := MvPolynomial.X i
private abbrev C (L : Type u) [CommRing L] : L →+* A L := MvPolynomial.C
private abbrev N (a c : D) := C D a*X D 1-C D c*X D 0
private abbrev S := standardBinaryScalarGradedMap K D
private abbrev F (a c : D) := standardBinaryAffineNormalizeGraded D a c
private abbrev E (δ : D) := standardBinaryEulerGraded D δ
private abbrev J (δ : D) := standardBinaryEulerInfinityGraded D δ

def standardBinaryFiniteAxisGradedMap (a c δ : D) : G K →+*ᵍ G D :=
  (F D a c).comp ((E D δ).comp (S K D))
def standardBinaryReciprocalAxisGradedMap (a c δ : D) : G K →+*ᵍ G D :=
  (F D a c).comp ((J D δ).comp (S K D))

private theorem scalar_X (i : Fin 2) : S K D (X K i)=X D i := MvPolynomial.map_X _ _
private theorem scalar_C (k : K) : S K D (C K k)=C D (algebraMap K D k) := MvPolynomial.map_C _ _

private theorem finite_X0 (δ : D) : E D δ (X D 0)=X D 1 := by
  let x : Fin 2 → A D := fun i => if i=0 then X D 1 else X D 0+C D δ*X D 1
  change (MvPolynomial.aeval x) (X D 0)=X D 1
  exact (MvPolynomial.aeval_X (R := D) x 0).trans (ite_eq_left rfl)
private theorem finite_X1 (δ : D) : E D δ (X D 1)=X D 0+C D δ*X D 1 := by
  let x : Fin 2 → A D := fun i => if i=0 then X D 1 else X D 0+C D δ*X D 1
  change (MvPolynomial.aeval x) (X D 1)=_
  exact (MvPolynomial.aeval_X (R := D) x 1).trans (ite_eq_right (by decide))
private theorem finite_C (δ d : D) : E D δ (C D d)=C D d := by
  let x : Fin 2 → A D := fun i => if i=0 then X D 1 else X D 0+C D δ*X D 1
  change (MvPolynomial.aeval x) (C D d)=C D d
  exact MvPolynomial.aeval_C (f := x) d
private theorem reciprocal_X0 (δ : D) : J D δ (X D 0)=C D δ*X D 1-X D 0 := by
  let x : Fin 2 → A D := fun i => if i=0 then C D δ*X D 1-X D 0 else X D 1
  change (MvPolynomial.aeval x) (X D 0)=_
  exact (MvPolynomial.aeval_X (R := D) x 0).trans (ite_eq_left rfl)
private theorem reciprocal_X1 (δ : D) : J D δ (X D 1)=X D 1 := by
  let x : Fin 2 → A D := fun i => if i=0 then C D δ*X D 1-X D 0 else X D 1
  change (MvPolynomial.aeval x) (X D 1)=_
  exact (MvPolynomial.aeval_X (R := D) x 1).trans (ite_eq_right (by decide))
private theorem reciprocal_C (δ d : D) : J D δ (C D d)=C D d := by
  let x : Fin 2 → A D := fun i => if i=0 then C D δ*X D 1-X D 0 else X D 1
  change (MvPolynomial.aeval x) (C D d)=C D d
  exact MvPolynomial.aeval_C (f := x) d

theorem standardBinaryFiniteAxisGradedMap_rows (a c δ : D) :
    standardBinaryFiniteAxisGradedMap K D a c δ (X K 0)=N D a c ∧
    standardBinaryFiniteAxisGradedMap K D a c δ (X K 1)=X D 0+C D δ*N D a c := by
  constructor
  · change F D a c (E D δ (S K D (X K 0)))=_
    rw [scalar_X,finite_X0,standardBinaryAffineNormalize_X1]
  · change F D a c (E D δ (S K D (X K 1)))=_
    rw [scalar_X,finite_X1,map_add,map_mul,standardBinaryAffineNormalize_X0,
      standardBinaryAffineNormalize_C,standardBinaryAffineNormalize_X1]

theorem standardBinaryReciprocalAxisGradedMap_rows (a c δ : D) :
    standardBinaryReciprocalAxisGradedMap K D a c δ (X K 0)=C D δ*N D a c-X D 0 ∧
    standardBinaryReciprocalAxisGradedMap K D a c δ (X K 1)=N D a c := by
  constructor
  · change F D a c (J D δ (S K D (X K 0)))=_
    rw [scalar_X,reciprocal_X0,map_sub,map_mul,standardBinaryAffineNormalize_X0,
      standardBinaryAffineNormalize_C,standardBinaryAffineNormalize_X1]
  · change F D a c (J D δ (S K D (X K 1)))=_
    rw [scalar_X,reciprocal_X1,standardBinaryAffineNormalize_X1]

theorem standardBinaryAxisGradedMap_constants (a c δ : D) (k : K) :
    standardBinaryFiniteAxisGradedMap K D a c δ (C K k)=C D (algebraMap K D k) ∧
    standardBinaryReciprocalAxisGradedMap K D a c δ (C K k)=C D (algebraMap K D k) := by
  constructor
  · change F D a c (E D δ (S K D (C K k)))=_
    rw [scalar_C,finite_C,standardBinaryAffineNormalize_C]
  · change F D a c (J D δ (S K D (C K k)))=_
    rw [scalar_C,reciprocal_C,standardBinaryAffineNormalize_C]

theorem standardBinaryFiniteAxisGradedMap_actual_proj (a : Dˣ) (c δ : D) :
    ∃ hF : HomogeneousIdeal.irrelevant (G D)≤
      (HomogeneousIdeal.irrelevant (G K)).map (standardBinaryFiniteAxisGradedMap K D (a : D) c δ),
    Proj.map (standardBinaryFiniteAxisGradedMap K D (a : D) c δ) hF =
      (standardBinaryAffineNormalizeIso D a c).hom≫(standardBinaryEulerChangeIso D δ).hom≫
        standardBinaryScalarProjection K D := by
  change ∃ hF, Proj.map (standardBinaryFiniteAxisGradedMap K D (a : D) c δ) hF =
      Proj.map (F D (a : D) c) _ ≫ Proj.map (E D δ) _ ≫ Proj.map (S K D) _
  rw [← Proj.map_comp,← Proj.map_comp]
  exact ⟨_,rfl⟩

theorem standardBinaryReciprocalAxisGradedMap_actual_proj (a : Dˣ) (c δ : D) :
    ∃ hF : HomogeneousIdeal.irrelevant (G D)≤
      (HomogeneousIdeal.irrelevant (G K)).map (standardBinaryReciprocalAxisGradedMap K D (a : D) c δ),
    Proj.map (standardBinaryReciprocalAxisGradedMap K D (a : D) c δ) hF =
      (standardBinaryAffineNormalizeIso D a c).hom≫(standardBinaryEulerInfinityChangeIso D δ).hom≫
        standardBinaryScalarProjection K D := by
  change ∃ hF, Proj.map (standardBinaryReciprocalAxisGradedMap K D (a : D) c δ) hF =
      Proj.map (F D (a : D) c) _ ≫ Proj.map (J D δ) _ ≫ Proj.map (S K D) _
  rw [← Proj.map_comp,← Proj.map_comp]
  exact ⟨_,rfl⟩

end EPIPaperI.CobleSecondBlowupChart
