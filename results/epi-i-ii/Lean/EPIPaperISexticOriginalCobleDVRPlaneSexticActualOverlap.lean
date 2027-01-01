import EPIPaperISexticOriginalCobleDVRPlaneChartIso
import EPIPaperISexticOriginalImplicitEquation
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The literal fixed original sextic on the genuine relative marked Coble
plane obeys the degree-six coefficient frame equation before coefficient
specialization. All scalars are actual sections on one common relative open. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry HomogeneousLocalization CategoryTheory Opposite
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev R := MvPolynomial (Fin 3) (PowerSeries K)
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev S := Proj (G K)
private abbrev Y (i : Fin 3) : R K := MvPolynomial.X i
private abbrev U (i : Fin 3) := Proj.basicOpen (G K) (Y K i)
private theorem hY (i : Fin 3) : Y K i ∈ G K 1 := MvPolynomial.isHomogeneous_X _ _

abbrev originalCobleDVRPlaneFixedHomogeneousSextic : R K :=
  (MvPolynomial.map (σ := Fin 3) (PowerSeries.C : K →+* PowerSeries K))
    (literalSexticImplicitEquation K)

theorem originalCobleDVRPlaneFixedHomogeneousSextic_degree :
    originalCobleDVRPlaneFixedHomogeneousSextic K ∈ G K 6 :=
  (literalSexticImplicitEquation_homogeneous K).map _

private abbrev F0 := originalCobleDVRPlaneFixedHomogeneousSextic K
def originalCobleDVRPlaneFixedSexticFraction (i : Fin 3) : Away (G K) (Y K i) :=
  Away.mk (G K) (hY K i) 6 (F0 K) (originalCobleDVRPlaneFixedHomogeneousSextic_degree K)

def originalCobleDVRPlaneActualCoordinateRatio (j i : Fin 3) : Away (G K) (Y K j) :=
  Away.mk (G K) (hY K j) 1 (Y K i) (hY K i)

abbrev originalCobleDVRPlaneSexticOnActualSubopen (i : Fin 3) (V : (S K).Opens) (hi : V ≤ U K i) :
    Γ(S K,V) :=
  (S K).presheaf.map (homOfLE hi).op
    (Proj.awayToSection (G K) (Y K i) (originalCobleDVRPlaneFixedSexticFraction K i))

abbrev originalCobleDVRPlaneRatioOnActualSubopen (j i : Fin 3) (V : (S K).Opens) (hj : V ≤ U K j) :
    Γ(S K,V) :=
  (S K).presheaf.map (homOfLE hj).op
    (Proj.awayToSection (G K) (Y K j) (originalCobleDVRPlaneActualCoordinateRatio K j i))

private theorem originalSexticFraction_compare {R : Type u} [CommRing R] {M : Submonoid R}
    (s t : M) (F : R) :
    Localization.mk F (t^6) =
      (Localization.mk (s : R) t)^6 * Localization.mk F (s^6) := by
  rw [Localization.mk_pow,Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change ((t : R)^6*(s : R)^6)*F = (t : R)^6*((s : R)^6*F)
  ring

theorem originalCobleDVRPlaneFixedSextic_actual_overlap (i j : Fin 3)
    (V : (S K).Opens) (hi : V ≤ U K i) (hj : V ≤ U K j) :
    originalCobleDVRPlaneSexticOnActualSubopen K j V hj =
      (originalCobleDVRPlaneRatioOnActualSubopen K j i V hj)^6 *
        originalCobleDVRPlaneSexticOnActualSubopen K i V hi := by
  let r := originalCobleDVRPlaneRatioOnActualSubopen K j i V hj
  let Fi := originalCobleDVRPlaneSexticOnActualSubopen K i V hi
  let Fj := originalCobleDVRPlaneSexticOnActualSubopen K j V hj
  change Fj = r^6 * Fi
  apply Proj.ext
  funext x
  apply HomogeneousLocalization.val_injective
  let xi : U K i := ⟨x.val,hi x.property⟩
  let xj : U K j := ⟨x.val,hj x.property⟩
  let _ := x.val.isPrime
  let M := x.val.asHomogeneousIdeal.toIdeal.primeCompl
  let s : M := ⟨Y K i,xi.property⟩
  let t : M := ⟨Y K j,xj.property⟩
  let Q := Localization M
  let F := F0 K
  have hv (a : Fin 3) (ha : V ≤ U K a) :
      ((originalCobleDVRPlaneSexticOnActualSubopen K a V ha).val x).val =
        (Localization.mk F ((⟨Y K a,ha x.property⟩ : M)^6) : Q) := by
    let y : U K a := ⟨x.val,ha x.property⟩
    change ((Proj.awayToSection (G K) (Y K a)
      (originalCobleDVRPlaneFixedSexticFraction K a)).val y).val = _
    exact (Proj.val_awayToSection_mk_apply (𝒜 := G K) (hY K a) 6 F
      (originalCobleDVRPlaneFixedHomogeneousSextic_degree K) y).trans
      (congrArg (Localization.mk F) (Subtype.ext rfl))
  have hvj : (Fj.val x).val = (Localization.mk F (t^6) : Q) := hv j hj
  have hvi : (Fi.val x).val = (Localization.mk F (s^6) : Q) := hv i hi
  have hr : (r.val x).val = (Localization.mk (Y K i) t : Q) := by
    change ((Proj.awayToSection (G K) (Y K j)
      (originalCobleDVRPlaneActualCoordinateRatio K j i)).val xj).val = _
    simpa only [originalCobleDVRPlaneActualCoordinateRatio,pow_one] using
      (Proj.val_awayToSection_mk_apply (𝒜 := G K) (hY K j) 1
        (Y K i) (by simpa only [one_nsmul] using hY K i) xj)
  have hp : ((r^6).val x).val = ((Localization.mk (Y K i) t : Q)^6) :=
    (congrArg HomogeneousLocalization.val (Proj.pow_apply (G K) r x 6)).trans
      ((HomogeneousLocalization.val_pow _ _).trans (congrArg (fun z : Q => z^6) hr))
  calc
    (Fj.val x).val = Localization.mk F (t^6) := hvj
    _ = ((Localization.mk (Y K i) t : Q)^6) * Localization.mk F (s^6) :=
      originalSexticFraction_compare s t F
    _ = ((r^6).val x).val * (Fi.val x).val := congrArg₂ (· * ·) hp.symm hvi.symm
    _ = _ :=
      ((congrArg HomogeneousLocalization.val (Proj.mul_apply (G K) (r^6) Fi x)).trans
        (HomogeneousLocalization.val_mul _ _)).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
