import EPIPaperIActualOriginalTenCenterX0A743
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! A scheme-theoretic input for the affine Rees universal property: the
given original ideal restricts to the actual same-roster affine ideal sheaf,
not just to a matching ideal on its global sections. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.AffineUPCenter

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.A743

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev affineUPCenter (a b : Fin 10 → K) : (affinePlane K).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    ((EPI.MarkedCenter.center (fun i : Fin 10 => (a i, b i))).map
      (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom)

/-- Input ideal sheaf of the affine blowup lifting theorem. -/
theorem originalTen_comap_parameterization_eq_affineUPCenter (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    I.comap (parameterization K) = affineUPCenter a b := by
  let R := CommRingCat.of (Poly₂ K)
  let A := affinePlane K
  let e := (Scheme.ΓSpecIso R).inv
  let W : A.affineOpens := ⟨⊤, isAffineOpen_top A⟩
  let J : Ideal (Poly₂ K) := EPI.MarkedCenter.center (fun i : Fin 10 => (a i, b i))
  let L : Ideal Γ(A, ⊤) := (I.comap (parameterization K)).ideal W
  let F := affineUPCenter a b
  have hρ : L.comap e.hom = J := originalTen_centerIdeal_X₀_eq_A743 a b I hI
  have hL : L = J.map e.hom :=
    (Ideal.map_comap_of_surjective e.hom (ConcreteCategory.bijective_of_isIso e).2 L).symm.trans
      (congrArg (fun M : Ideal (Poly₂ K) => M.map e.hom) hρ)
  have hF := (Scheme.IdealSheafData.equivOfIsAffine (X := A)).apply_symm_apply (J.map e.hom)
  change F.ideal W = J.map e.hom at hF
  exact Scheme.IdealSheafData.ext_of_isAffine (hL.trans hF.symm)

end
end EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.AffineUPCenter
