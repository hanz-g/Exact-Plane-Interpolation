import EPIPaperISexticOriginalCobleReesAffineLocalizationSquare
import EPIPaperISexticOriginalCoblePlaneSexticIdealSheafCharts

/-! Exact original pullback to the real left Rees chart. The principal
generator is the same original degree-zero sextic equation, before
localization and division by the exceptional generator. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open OverOriginalPlane TwoOpenBase TwoOpenRees TwoOpenRelativeGlue SupportOverlap
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))

abbrev originalCobleOldReesPlaneCoeff :
    PlaneChart K 0 →+* OriginalCobleOldReesChartRing K t :=
  (algebraMap (Poly₂ K) (OriginalCobleOldReesChartRing K t)).comp (dehomogenize K)

abbrev originalCobleOldReesSexticPullback : OriginalCobleOldReesChartRing K t :=
  originalCobleOldReesPlaneCoeff K t (originalCoblePlaneChartSextic K 0)

theorem originalCobleOldReesAffine_projection :
    originalCobleOldReesAffineToGlued K t ≫ originalCobleGluedOldProjection K =
      Spec.map (CommRingCat.ofHom (originalCobleOldReesPlaneCoeff K t)) ≫
        originalCoblePlaneChartSpecInclusion K 0 := by
  let a := originalCobleOldReesAffineToLeft K t
  let b := originalCobleOldLeftEmbedding K
  let π := originalCobleGluedOldProjection K
  let p := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
  let c := originalCoblePlaneChartSpecInclusion K 0
  let δ := CommRingCat.ofHom (dehomogenize K)
  let φ := CommRingCat.ofHom (algebraMap (Poly₂ K) (OriginalCobleOldReesChartRing K t))
  let v := CommRingCat.ofHom (originalCobleOldReesPlaneCoeff K t)
  have hLeft : p ≫ parameterization K = b ≫ π :=
    (originalTwoOpen_left_cartesian (originalCobleOldRosterA K) (originalCobleOldRosterB K)
      (originalCobleOldCenterIdeal K) rfl).w
  have hRees : a ≫ p = Spec.map φ :=
    reesActualChart_awayι_projToBaseSpec (OriginalCobleOldCoordinateCenter K) t
  have hPlane : parameterization K = Spec.map δ ≫ c := rfl
  have hCoeff : δ ≫ φ = v := by
    apply CommRingCat.hom_ext
    rfl
  change (a ≫ b) ≫ π = Spec.map v ≫ c
  calc
    (a ≫ b) ≫ π = a ≫ (b ≫ π) := Category.assoc a b π
    _ = a ≫ (p ≫ parameterization K) := congrArg (fun z => a ≫ z) hLeft.symm
    _ = (a ≫ p) ≫ parameterization K := (Category.assoc a p (parameterization K)).symm
    _ = Spec.map φ ≫ parameterization K := congrArg (fun z => z ≫ parameterization K) hRees
    _ = Spec.map φ ≫ (Spec.map δ ≫ c) := congrArg (fun z => Spec.map φ ≫ z) hPlane
    _ = (Spec.map φ ≫ Spec.map δ) ≫ c := (Category.assoc (Spec.map φ) (Spec.map δ) c).symm
    _ = Spec.map (δ ≫ φ) ≫ c := congrArg (fun z => z ≫ c) (Spec.map_comp δ φ).symm
    _ = Spec.map v ≫ c := congrArg (fun z => Spec.map z ≫ c) hCoeff

private theorem mapExplicitSingleton {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x : A) :
    (Ideal.span (Set.singleton x)).map f = Ideal.span (Set.singleton (f x)) := by
  rw [Ideal.map_span]
  apply congrArg Ideal.span
  ext y
  constructor
  · rintro ⟨z,hz,hy⟩
    exact Set.mem_singleton_iff.mpr
      (hy.symm.trans (congrArg f (Set.mem_singleton_iff.mp hz)))
  · intro hy
    exact ⟨x,Set.mem_singleton x,(Set.mem_singleton_iff.mp hy).symm⟩

theorem originalCobleOldReesTotalSexticIdeal :
    (((literalSexticOriginalQuotientToPlane K).ker.comap
      (originalCobleGluedOldProjection K)).comap (originalCobleOldReesAffineToGlued K t)) =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span (Set.singleton (originalCobleOldReesSexticPullback K t))).map
          (Scheme.ΓSpecIso (CommRingCat.of (OriginalCobleOldReesChartRing K t))).inv.hom) := by
  let I := (literalSexticOriginalQuotientToPlane K).ker
  let a := originalCobleOldReesAffineToGlued K t
  let π := originalCobleGluedOldProjection K
  let c := originalCoblePlaneChartSpecInclusion K 0
  let v := CommRingCat.ofHom (originalCobleOldReesPlaneCoeff K t)
  let S := CommRingCat.of (OriginalCobleOldReesChartRing K t)
  let R := CommRingCat.of (PlaneChart K 0)
  let P : Ideal (PlaneChart K 0) := Ideal.span (Set.singleton (originalCoblePlaneChartSextic K 0))
  have hP : I.comap c = Scheme.IdealSheafData.ofIdealTop
      (P.map (Scheme.ΓSpecIso R).inv.hom) := by
    have hMap : P.map (Scheme.ΓSpecIso R).inv.hom =
        Ideal.span (Set.singleton (originalCoblePlaneChartSexticGlobal K 0)) :=
      mapExplicitSingleton (Scheme.ΓSpecIso R).inv.hom (originalCoblePlaneChartSextic K 0)
    exact (originalCoblePlaneSexticIdealOnSpecChart K 0).trans
      (congrArg (fun D : Ideal Γ(Spec R, (⊤ : (Spec R).Opens)) =>
        (Scheme.IdealSheafData.ofIdealTop D : (Spec R).IdealSheafData)) hMap.symm)
  have hSpan : P.map v.hom =
      Ideal.span (Set.singleton (originalCobleOldReesSexticPullback K t)) :=
    mapExplicitSingleton (originalCobleOldReesPlaneCoeff K t) (originalCoblePlaneChartSextic K 0)
  calc
    (I.comap π).comap a = I.comap (a ≫ π) :=
      (Scheme.IdealSheafData.comap_comp I a π).symm
    _ = I.comap (Spec.map v ≫ c) :=
      congrArg (fun z => I.comap z) (originalCobleOldReesAffine_projection K t)
    _ = (I.comap c).comap (Spec.map v) := Scheme.IdealSheafData.comap_comp I (Spec.map v) c
    _ = (Scheme.IdealSheafData.ofIdealTop (P.map (Scheme.ΓSpecIso R).inv.hom)).comap
          (Spec.map v) :=
      congrArg (fun J : (OriginalCoblePlaneChartSpec K 0).IdealSheafData =>
        J.comap (Spec.map v)) hP
    _ = Scheme.IdealSheafData.ofIdealTop ((P.map v.hom).map (Scheme.ΓSpecIso S).inv.hom) :=
      Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv v P
    _ = _ := congrArg (fun D : Ideal (OriginalCobleOldReesChartRing K t) =>
      Scheme.IdealSheafData.ofIdealTop (D.map (Scheme.ΓSpecIso S).inv.hom)) hSpan

end EPIPaperISexticProj.E0AlgebraicSpecialization
