import EPIPaperISexticActualAffineImageBranchJet
import Mathlib.RingTheory.Ideal.Cotangent

/-! The dual-number maps induce a surjection from the ideal of the common image point modulo its
square onto the two first-order components. -/
noncomputable section

open AlgebraicGeometry HomogeneousLocalization

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type*) [Field K]

private theorem imageFactor_scalar (c : K) :
    actualImageFactorRing K (algebraMap K (AffineImageRing K) c) =
      algebraMap K (SrcA K) c := by
  change actualImageFactorRing K
    (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.C c)) = _
  exact (RingHom.congr_fun (actualImageFactorRing_comp K) (MvPolynomial.C c)).trans
    ((affinePlaneMap K).commutes c)

theorem actualAffineImageParamJet_scalar (a : K) (u : IsUnit a) (c : K) :
    actualAffineImageParamJet K a u (algebraMap K (AffineImageRing K) c) =
      algebraMap K (TrivSqZeroExt K K) c := by
  unfold actualAffineImageParamJet
  rw [RingHom.comp_apply, imageFactor_scalar K]
  unfold paramAtA
  change Away.lift (grade K) _ _
    (algebraMap (grade K 0) (SrcA K) (algebraMap K (grade K 0) c)) = _
  rw [Away.lift_algebraMap, SetLike.GradeZero.coe_algebraMap]
  exact MvPolynomial.eval₂Hom_C _ _ _

theorem actualAffineImageParamRead_scalar (a : K) (u : IsUnit a) (c : K) :
    actualAffineImageParamRead K a u (algebraMap K (AffineImageRing K) c) = c := by
  have h := RingHom.congr_fun (actualAffineImageParamJet_reduce K a u)
    (algebraMap K (AffineImageRing K) c)
  change (actualAffineImageParamJet K a u (algebraMap K (AffineImageRing K) c)).fst =
    actualAffineImageParamRead K a u (algebraMap K (AffineImageRing K) c) at h
  rw [actualAffineImageParamJet_scalar K a u] at h
  exact h.symm

/-- Actual linear first-order output on the whole affine image ring. -/
def actualAffineImageJetLinear (a : K) (u : IsUnit a) : AffineImageRing K →ₗ[K] K where
  toFun x := (actualAffineImageParamJet K a u x).snd
  map_add' x y := by
    rw [map_add, TrivSqZeroExt.snd_add]
  map_smul' c x := by
    have hx : c • x = algebraMap K (AffineImageRing K) c * x := Algebra.smul_def c x
    rw [hx, RingHom.id_apply, smul_eq_mul, map_mul, actualAffineImageParamJet_scalar K a u]
    change c * (actualAffineImageParamJet K a u x).snd +
      0 * (actualAffineImageParamJet K a u x).fst = _
    rw [zero_mul, add_zero]

/-- The genuine affine closed point's ideal; its residue map is the E0
arrow just checked by the two actual branches. -/
def actualAffineE0PointIdeal (a : K) (u : IsUnit a) : Ideal (AffineImageRing K) :=
  RingHom.ker (actualAffineImageParamRead K a u)

private theorem actualAffineImageJetLinear_mul_zero (a : K) (u : IsUnit a)
    (x y : AffineImageRing K) (hx : actualAffineImageParamRead K a u x = 0)
    (hy : actualAffineImageParamRead K a u y = 0) :
    actualAffineImageJetLinear K a u (x*y) = 0 := by
  have hx' : (actualAffineImageParamJet K a u x).fst = 0 :=
    (RingHom.congr_fun (actualAffineImageParamJet_reduce K a u) x).trans hx
  have hy' : (actualAffineImageParamJet K a u y).fst = 0 :=
    (RingHom.congr_fun (actualAffineImageParamJet_reduce K a u) y).trans hy
  change (actualAffineImageParamJet K a u (x*y)).snd = 0
  rw [map_mul]
  change (actualAffineImageParamJet K a u x).fst*(actualAffineImageParamJet K a u y).snd +
    (actualAffineImageParamJet K a u x).snd*(actualAffineImageParamJet K a u y).fst = 0
  rw [hx', hy', zero_mul, mul_zero, add_zero]

variable (a r : K) (u : IsUnit a) (v : IsUnit (r*a))

private def actualAffineE0IdealPair :
    ↥(actualAffineE0PointIdeal K a u) →ₗ[K] K × K :=
  ((actualAffineImageJetLinear K a u).prod (actualAffineImageJetLinear K (r*a) v)).comp
    ((actualAffineE0PointIdeal K a u).restrictScalars K).subtype

private theorem actualAffineE0IdealPair_products
    (ha : a^5*PaperISexticLift.U r = 1) (hr : PaperISexticLift.quartic r = 0)
    (x y : ↥(actualAffineE0PointIdeal K a u)) :
    actualAffineE0IdealPair K a r u v (x*y) = 0 := by
  have hx : actualAffineImageParamRead K a u x = 0 := x.property
  have hy : actualAffineImageParamRead K a u y = 0 := y.property
  have he := actualSameLiftAffineImage_read_eq K a r u v ha hr
  apply Prod.ext
  · exact actualAffineImageJetLinear_mul_zero K a u x y hx hy
  · exact actualAffineImageJetLinear_mul_zero K (r*a) v x y
      ((RingHom.congr_fun he x).symm.trans hx) ((RingHom.congr_fun he y).symm.trans hy)

/-- Original pair's first-order map from the genuine common affine image
point's module m/m². Does not identify this with a named global Q-stalk. -/
def actualAffineE0Cotangent
    (ha : a^5*PaperISexticLift.U r = 1) (hr : PaperISexticLift.quartic r = 0) :
    (actualAffineE0PointIdeal K a u).Cotangent →ₗ[K] K × K :=
  Ideal.Cotangent.lift (actualAffineE0IdealPair K a r u v)
    (actualAffineE0IdealPair_products K a r u v ha hr)

theorem actualAffineE0Cotangent_onClass
    (ha : a^5*PaperISexticLift.U r = 1) (hr : PaperISexticLift.quartic r = 0)
    (x : ↥(actualAffineE0PointIdeal K a u)) :
    actualAffineE0Cotangent K a r u v ha hr ((actualAffineE0PointIdeal K a u).toCotangent x) =
      ((actualAffineImageParamJet K a u x).snd, (actualAffineImageParamJet K (r*a) v x).snd) :=
  Ideal.Cotangent.lift_toCotangent _ _ x

end EPIPaperISexticProj
