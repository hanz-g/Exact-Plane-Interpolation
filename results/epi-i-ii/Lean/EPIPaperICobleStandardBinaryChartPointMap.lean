import EPIPaperICobleStandardBinaryPointScale
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! A ring map out of the true D₊(X₀) chart is the point with its
literal homogeneous coordinates (1,w). Under a graded map, compute
the new homogeneous coordinates by composition. This allows actual
Euler points on one common localized native τ-chart to be compared
even when the two first affines have different coefficient rings. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (D : Type u) [CommRing D] {R : Type u} [CommRing R]
private abbrev G (A : Type u) [CommRing A] := MvPolynomial.homogeneousSubmodule (Fin 2) A
private abbrev X (A : Type u) [CommRing A] (i : Fin 2) : MvPolynomial (Fin 2) A := MvPolynomial.X i
private abbrev H := standardBinaryChartRing D 0
private theorem hx (A : Type u) [CommRing A] (i : Fin 2) : X A i∈G A 1 :=
  MvPolynomial.isHomogeneous_X A i

def standardBinaryChartZeroPointCoordinates (k : H D →+* R) : MvPolynomial (Fin 2) D →+* R :=
  k.comp (standardBinaryNormalize D 0).toRingHom

theorem standardBinaryChartZeroPointCoordinates_C (k : H D →+* R) (a : D) :
    standardBinaryChartZeroPointCoordinates D k (MvPolynomial.C a) =
      k (algebraMap D (H D) a) := by
  change k (MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := D) 0) (MvPolynomial.C a))=_
  exact congrArg k (MvPolynomial.aeval_C (f := TauCeti.MvPolynomial.awayXRatio (R := D) 0) a)

theorem standardBinaryChartZeroPointCoordinates_X (k : H D →+* R) (i : Fin 2) :
    standardBinaryChartZeroPointCoordinates D k (X D i) =
      k (TauCeti.MvPolynomial.awayXRatio (R := D) 0 i) := by
  change k (MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := D) 0) (X D i))=_
  exact congrArg k (MvPolynomial.aeval_X (R := D) (TauCeti.MvPolynomial.awayXRatio (R := D) 0) i)

theorem standardBinaryChartZeroPointCoordinates_X0 (k : H D →+* R) :
    standardBinaryChartZeroPointCoordinates D k (X D 0)=1 :=
  (standardBinaryChartZeroPointCoordinates_X D k 0).trans
    ((congrArg k (TauCeti.MvPolynomial.awayXRatio_self (R := D) 0)).trans (map_one k))

theorem standardBinaryChartZeroPointCoordinates_unit (k : H D →+* R) :
    IsUnit (standardBinaryChartZeroPointCoordinates D k (X D 0)) :=
  (standardBinaryChartZeroPointCoordinates_X0 D k).symm ▸ isUnit_one

theorem standardBinaryChartZeroPointCoordinates_lift (k : H D →+* R) :
    Away.lift (G D) (standardBinaryChartZeroPointCoordinates D k)
      (standardBinaryChartZeroPointCoordinates_unit D k)=k := by
  let p := standardBinaryChartZeroPointCoordinates D k
  let h := standardBinaryChartZeroPointCoordinates_unit D k
  have h1 : h.unit=1 := Units.ext ((IsUnit.unit_spec h).trans
    (standardBinaryChartZeroPointCoordinates_X0 D k))
  apply standardBinaryChartZero_ringHom_ext D
  · intro d
    rw [← Away.mk_zero_eq_algebraMap (𝒜 := G D) (hx D 0) d,Away.lift_mk,pow_zero]
    simp only [inv_one,Units.val_one,mul_one,Away.mk_zero_eq_algebraMap]
    change standardBinaryChartZeroPointCoordinates D k (MvPolynomial.C d)=k (algebraMap D (H D) d)
    exact standardBinaryChartZeroPointCoordinates_C D k d
  · rw [TauCeti.MvPolynomial.awayXRatio_def,Away.lift_mk,pow_one]
    change p (X D 1)*(↑(h.unit⁻¹) : R)=_
    have he := standardBinaryChartZeroPointCoordinates_X D k 1
    rw [h1,inv_one,Units.val_one,mul_one]
    exact he

variable (K : Type u) [CommRing K]
theorem standardBinaryChartZeroPoint_map
    (F : G K →+*ᵍ G D)
    (hF : HomogeneousIdeal.irrelevant (G D)≤(HomogeneousIdeal.irrelevant (G K)).map F)
    (k : H D →+* R)
    (hk : IsUnit (standardBinaryChartZeroPointCoordinates D k (F (X K 0)))) :
    Spec.map (CommRingCat.ofHom k)≫standardBinaryChartArrow D 0≫Proj.map F hF =
      Spec.map (CommRingCat.ofHom (Away.lift (G K)
        ((standardBinaryChartZeroPointCoordinates D k).comp F.toRingHom) hk))≫
        standardBinaryChartArrow K 0 := by
  let η := standardBinaryChartZeroPointCoordinates D k
  let h := standardBinaryChartZeroPointCoordinates_unit D k
  let a := Proj.awayι (G D) (X D 0) (hx D 0) Nat.one_pos
  let b := Proj.awayι (G D) (F (X K 0)) (GradedRingHom.map_mem F (hx K 0)) Nat.one_pos
  have he : Spec.map (CommRingCat.ofHom (Away.lift (G D) η h))≫a =
      Spec.map (CommRingCat.ofHom (Away.lift (G D) η hk))≫b :=
    Proj.SpecMap_awayLift_awayι_eq η (hx D 0) Nat.one_pos
      (GradedRingHom.map_mem F (hx K 0)) Nat.one_pos h hk
  have hl : Away.lift (G D) η h=k := standardBinaryChartZeroPointCoordinates_lift D k
  have hc := Proj.SpecMap_awayLift_awayι_comp_map F hF (hx K 0) Nat.one_pos
    (GradedRingHom.map_mem F (hx K 0)) rfl η hk hk
  calc
    _ = (Spec.map (CommRingCat.ofHom (Away.lift (G D) η h))≫a)≫Proj.map F hF := by
      rw [hl]
      exact (Category.assoc _ _ _).symm
    _ = (Spec.map (CommRingCat.ofHom (Away.lift (G D) η hk))≫b)≫Proj.map F hF :=
      congrArg (fun z => z≫Proj.map F hF) he
    _ = _ := (Category.assoc _ _ _).trans hc

end EPIPaperI.CobleSecondBlowupChart
