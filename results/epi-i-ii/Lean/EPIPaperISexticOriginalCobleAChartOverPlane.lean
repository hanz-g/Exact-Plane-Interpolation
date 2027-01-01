import EPIPaperISexticOriginalCobleAffineConductor

/-! The A-chart of the original sextic over the *original* plane affine
parameterization. This is the whole native chart and its actual cartesian
square, not the earlier agreement at the ten field-valued points. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.Reverse (toChart toChart_X toChart_C)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private theorem originalCobleStageCoordinateWrite :
    (planeWrite K).toRingHom = (toChart K : Poly₂ K →+* Tgt0 K) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact ((planeWrite K).commutes c).trans (toChart_C K c).symm
  · intro i
    have hw : planeWrite K (MvPolynomial.X i) = planeRatio K i.succ := by
      rw [planeWrite,MvPolynomial.aeval_X]
    exact hw.trans (toChart_X K i).symm

theorem originalCobleAffinePlaneQuotient_degreeZero :
    ((literalY0AffineImageToNamedChart K).symm.toRingHom).comp (literalY0GradedAway K) =
      (originalCobleAffinePlaneQuotient K).comp (dehomogenize K) := by
  let d : Tgt0 K →+* Poly₂ K := dehomogenize K
  let v : Poly₂ K →+* Tgt0 K := toChart K
  let G := ((literalY0AffineImageToNamedChart K).symm.toRingHom).comp (literalY0GradedAway K)
  let f := actualImageFactorRing K
  let q := originalCobleAffinePlaneQuotient K
  apply RingHom.ext
  intro z
  apply actualImageFactorRing_injective K
  have hbase : f (G z) = chartPullback K z :=
    RingHom.congr_fun (literalY0AffineImageToNamedChart_factor K) z
  have hpol : f (q (d z)) = chartPullback K (planeWrite K (d z)) :=
    RingHom.congr_fun (actualImageFactorRing_comp K) (d z)
  have hid : v (d z) = z :=
    RingHom.congr_fun (EPIPaperI.ActualPlaneChartZero.Equivalence.toChart_comp_dehomogenize K) z
  have hz : planeWrite K (d z) = z :=
    (RingHom.congr_fun (originalCobleStageCoordinateWrite K) (d z)).trans hid
  exact hbase.trans ((congrArg (chartPullback K) hz.symm).trans hpol.symm)

theorem originalCobleAChart_over_originalPlane :
    originalY0SpecInclusion K ≫ literalSexticOriginalQuotientToPlane K =
      Spec.map (CommRingCat.ofHom (originalCobleAffinePlaneQuotient K)) ≫ parameterization K := by
  let b := Spec.map (CommRingCat.ofHom (literalY0AffineImageToNamedChart K).symm.toRingHom)
  let c := Spec.map (CommRingCat.ofHom (literalY0GradedAway K))
  let π := literalSexticOriginalQuotientToPlane K
  let j := originalY0SpecInclusion K
  let r := Proj.awayι (literalSexticQuotientPiece K)
    (literalSexticGradedQuotientHom K (planeY K 0))
    ((literalSexticGradedQuotientHom K).map_mem (planeY_grade K 0)) Nat.zero_lt_one
  let p := Proj.awayι (planeGrade K) (planeY K 0) (planeY_grade K 0) Nat.zero_lt_one
  let d := CommRingCat.ofHom (dehomogenize K)
  let q := CommRingCat.ofHom (originalCobleAffinePlaneQuotient K)
  let o := (literalSexticQuotientY0Open K).ι
  let v := (literalSexticQuotientY0Native K).inv
  have hvr : v ≫ o = r := rfl
  have hj : j = b ≫ r := by
    calc
      j = (literalSexticQuotientY0ChartIso K).inv ≫ o := rfl
      _ = (b ≫ v) ≫ o := congrArg (fun t => t ≫ o) (literalSexticQuotientY0ChartIso_inv K)
      _ = b ≫ (v ≫ o) := Category.assoc _ _ _
      _ = b ≫ r := congrArg (fun t => b ≫ t) hvr
  have hb : b ≫ c = Spec.map q ≫ Spec.map d := by
    let n := CommRingCat.ofHom (literalY0GradedAway K)
    let e := CommRingCat.ofHom (literalY0AffineImageToNamedChart K).symm.toRingHom
    have hc : n ≫ e = d ≫ q := by
      apply CommRingCat.hom_ext
      exact originalCobleAffinePlaneQuotient_degreeZero K
    exact (Spec.map_comp n e).symm.trans ((congrArg Spec.map hc).trans (Spec.map_comp d q))
  have hr : r ≫ π = c ≫ p := literalSexticQuotientY0Away_over_plane K
  calc
    j ≫ π = (b ≫ r) ≫ π := congrArg (fun t => t ≫ π) hj
    _ = b ≫ (r ≫ π) := Category.assoc _ _ _
    _ = b ≫ (c ≫ p) := congrArg (fun t => b ≫ t) hr
    _ = (b ≫ c) ≫ p := (Category.assoc _ _ _).symm
    _ = (Spec.map q ≫ Spec.map d) ≫ p := congrArg (fun t => t ≫ p) hb
    _ = Spec.map q ≫ (Spec.map d ≫ p) := Category.assoc _ _ _
    _ = Spec.map q ≫ parameterization K := rfl

theorem originalCobleAChart_over_originalPlane_cartesian :
    IsPullback (Spec.map (CommRingCat.ofHom (originalCobleAffinePlaneQuotient K)))
      (originalY0SpecInclusion K) (parameterization K) (literalSexticOriginalQuotientToPlane K) := by
  let s := originalY0SpecInclusion K
  let j := parameterization K
  let f := literalSexticOriginalQuotientToPlane K
  let g := Spec.map (CommRingCat.ofHom (originalCobleAffinePlaneQuotient K))
  let U := literalSexticQuotientY0Open K
  let P := originalOpen K
  let _ : IsOpenImmersion s := inferInstanceAs (IsOpenImmersion (originalY0SpecInclusion K))
  let _ : IsOpenImmersion j :=
    EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase.originalX₀CoverParameterization_openImmersion (K := K)
  have hj : j.opensRange = P :=
    EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase.originalX₀CoverParameterization_range (K := K)
  have hs : s.opensRange = U := by
    change ((literalSexticQuotientY0ChartIso K).inv ≫ U.ι).opensRange = U
    exact (Scheme.Hom.opensRange_comp_of_isIso _ U.ι).trans U.opensRange_ι
  have hpre : f ⁻¹ᵁ j.opensRange = s.opensRange :=
    (congrArg (fun W : (originalPlane K).Opens => f ⁻¹ᵁ W) hj).trans
      ((literalSexticQuotientY0_preimage K).trans hs.symm)
  exact IsOpenImmersion.isPullback g s j f (originalCobleAChart_over_originalPlane K) hpre

end EPIPaperISexticProj.E0AlgebraicSpecialization
