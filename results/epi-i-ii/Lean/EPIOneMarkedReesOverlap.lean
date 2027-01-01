import EPIOneMarkedReesContraction

/-! The literal u-t / v-t Rees overlap at the same marked affine point.
No identification of arbitrary compatible sections with base polynomials yet. -/

open HomogeneousLocalization AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIOneMarkedRees.Overlap
noncomputable section

variable {K : Type*} [Field K]

def productDegreeTwo (p : K × K) : reesAlgebra (markedIdeal p) :=
  degreeOne p 0 * degreeOne p 1

abbrev NativeOverlap (p : K × K) := Away (actualGrading p) (productDegreeTwo p)

def restrictLeft (p : K × K) : NativeChart p 0 →+* NativeOverlap p :=
  HomogeneousLocalization.awayMap (actualGrading p) (degreeOne_mem p 1) rfl

def restrictRight (p : K × K) : NativeChart p 1 →+* NativeOverlap p :=
  HomogeneousLocalization.awayMap (actualGrading p) (degreeOne_mem p 0)
    (mul_comm (degreeOne p 0) (degreeOne p 1))

def leftRatio (p : K × K) : NativeChart p 0 :=
  HomogeneousLocalization.Away.isLocalizationElem (degreeOne_mem p 0) (degreeOne_mem p 1)

def rightRatio (p : K × K) : NativeChart p 1 :=
  HomogeneousLocalization.Away.isLocalizationElem (degreeOne_mem p 1) (degreeOne_mem p 0)

theorem leftRatio_read (p : K × K) :
    (chartEquiv p 0 (leftRatio p) : Localization.Away (markedGenerator p 0)) =
      TauCeti.Localization.divBy (markedGenerator p 1) (markedGenerator p 0) := by
  simpa only [leftRatio, HomogeneousLocalization.Away.isLocalizationElem, pow_one] using
    chartEquiv_ratio p 0 1

theorem rightRatio_read (p : K × K) :
    (chartEquiv p 1 (rightRatio p) : Localization.Away (markedGenerator p 1)) =
      TauCeti.Localization.divBy (markedGenerator p 0) (markedGenerator p 1) := by
  simpa only [rightRatio, HomogeneousLocalization.Away.isLocalizationElem, pow_one] using
    chartEquiv_ratio p 1 0

theorem overlap_isLocalization_left (p : K × K) :
    letI := (restrictLeft p).toAlgebra
    IsLocalization.Away (leftRatio p) (NativeOverlap p) :=
  HomogeneousLocalization.Away.isLocalization_mul (degreeOne_mem p 0) (degreeOne_mem p 1)
    (rfl : productDegreeTwo p = degreeOne p 0 * degreeOne p 1) Nat.one_ne_zero

theorem overlap_isLocalization_right (p : K × K) :
    letI := (restrictRight p).toAlgebra
    IsLocalization.Away (rightRatio p) (NativeOverlap p) :=
  HomogeneousLocalization.Away.isLocalization_mul (degreeOne_mem p 1) (degreeOne_mem p 0)
    (mul_comm (degreeOne p 0) (degreeOne p 1) :
      productDegreeTwo p = degreeOne p 1 * degreeOne p 0) Nat.one_ne_zero

/-- The genuine intersection of the original two actual Proj opens. -/
def overlapIso (p : K × K) :
    Limits.pullback (chartInclusion p 0) (chartInclusion p 1) ≅
      Spec (CommRingCat.of (NativeOverlap p)) :=
  Proj.pullbackAwayιIso (actualGrading p) (degreeOne_mem p 0) Nat.one_pos
    (degreeOne_mem p 1) Nat.one_pos
    (rfl : productDegreeTwo p = degreeOne p 0 * degreeOne p 1)

theorem overlap_projection_left (p : K × K) :
    (overlapIso p).inv ≫ Limits.pullback.fst (chartInclusion p 0) (chartInclusion p 1) =
      Spec.map (CommRingCat.ofHom (restrictLeft p)) :=
  Proj.pullbackAwayιIso_inv_fst (actualGrading p) (degreeOne_mem p 0) Nat.one_pos
    (degreeOne_mem p 1) Nat.one_pos
    (rfl : productDegreeTwo p = degreeOne p 0 * degreeOne p 1)

theorem overlap_projection_right (p : K × K) :
    (overlapIso p).inv ≫ Limits.pullback.snd (chartInclusion p 0) (chartInclusion p 1) =
      Spec.map (CommRingCat.ofHom (restrictRight p)) :=
  Proj.pullbackAwayιIso_inv_snd (actualGrading p) (degreeOne_mem p 0) Nat.one_pos
    (degreeOne_mem p 1) Nat.one_pos
    (rfl : productDegreeTwo p = degreeOne p 0 * degreeOne p 1)

abbrev overlapCoeff (p : K × K) : R K →+* NativeOverlap p :=
  @algebraMap (R K) (NativeOverlap p) _ _
    (HomogeneousLocalization.algebra (actualGrading p) (Submonoid.powers (productDegreeTwo p)))

theorem overlap_restrictions_agree_base (p : K × K) (f : R K) :
    restrictLeft p (nativeCoeff p 0 f) = restrictRight p (nativeCoeff p 1 f) :=
  (show restrictLeft p (nativeCoeff p 0 f) = overlapCoeff p f from
      HomogeneousLocalization.awayMap_algebraMap (degreeOne_mem p 1)
        (rfl : productDegreeTwo p = degreeOne p 0 * degreeOne p 1) f).trans
    (show restrictRight p (nativeCoeff p 1 f) = overlapCoeff p f from
      HomogeneousLocalization.awayMap_algebraMap (degreeOne_mem p 0)
        (mul_comm (degreeOne p 0) (degreeOne p 1) :
          productDegreeTwo p = degreeOne p 1 * degreeOne p 0) f).symm

end
end EPIOneMarkedRees.Overlap
