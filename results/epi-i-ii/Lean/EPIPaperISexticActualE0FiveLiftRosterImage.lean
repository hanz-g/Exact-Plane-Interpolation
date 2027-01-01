import EPIPaperISexticActualE0FiveLiftRosterCore
import EPIPaperISexticActualSameLiftAffineImage

/-! Equal native ring reads, then the actual original affine Spec pair.
No definitional identification of dependent unit subtypes or of large
bundled scheme arrows is used. -/
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem actualE0ParamRead_of_parameter (K : Type*) [Field K]
    {x y : K} (h : x = y) (u : IsUnit x) (v : IsUnit y) :
    actualAffineImageParamRead K x u = actualAffineImageParamRead K y v := by
  subst y
  rfl

private def actualE0SpecRead (K : Type*) [Field K] (f : AffineImageRing K →+* K) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (AffineImageRing K)) :=
  Spec.map (CommRingCat.ofHom f)

namespace ActualE0FiveLiftRoster

variable {R : Type*} [CommRing R] {red : R →+* PaperIFiveSextic.F}
  (d : ActualE0FiveLiftRoster R red)
variable {K : Type*} [Field K] (inc : R →+* K) (hinj : Function.Injective inc)

theorem pair_affineImageRead_eq (i : ActualE0PairIndex) :
    actualAffineImageParamRead K (inc (d.left i)) (d.left_unit inc hinj i) =
      actualAffineImageParamRead K (inc (d.right i)) (d.right_unit inc hinj i) := by
  let a : K := inc (d.left i)
  let b : K := inc (d.right i)
  let r : K := inc (d.quotient i.1)
  let u : IsUnit a := d.left_unit inc hinj i
  let v : IsUnit b := d.right_unit inc hinj i
  let w : IsUnit (r*a) := d.ratio_right_unit inc hinj i
  have hs : b = r*a := d.right_parameter inc i
  have hL : actualAffineImageParamRead K a u = actualAffineImageParamRead K (r*a) w :=
    actualSameLiftAffineImage_read_eq K a r u w (d.left_E0 inc i) (d.quotient_E0 inc i)
  have hR : actualAffineImageParamRead K (r*a) w = actualAffineImageParamRead K b v :=
    actualE0ParamRead_of_parameter K hs.symm w v
  exact hL.trans hR

/-- Both ordered branches yield the same genuine affine Spec point. -/
theorem pair_on_affineImage (i : ActualE0PairIndex) :
    Spec.map (CommRingCat.ofHom (paramAtA (RingHom.id K) (d.left_unit inc hinj i))) ≫
        Spec.map (CommRingCat.ofHom (actualImageFactorRing K)) =
    Spec.map (CommRingCat.ofHom (paramAtA (RingHom.id K) (d.right_unit inc hinj i))) ≫
        Spec.map (CommRingCat.ofHom (actualImageFactorRing K)) := by
  let a : K := inc (d.left i)
  let b : K := inc (d.right i)
  let u : IsUnit a := d.left_unit inc hinj i
  let v : IsUnit b := d.right_unit inc hinj i
  have hL := actualAffineImageParamRead_Spec_factor K a u
  have hR := actualAffineImageParamRead_Spec_factor K b v
  have hRing : actualAffineImageParamRead K a u = actualAffineImageParamRead K b v :=
    d.pair_affineImageRead_eq inc hinj i
  exact Eq.trans (Eq.symm hL) (Eq.trans (congrArg (actualE0SpecRead K) hRing) hR)

end ActualE0FiveLiftRoster
end EPIPaperISexticProj
