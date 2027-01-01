import EPIPaperISexticOriginalCoblePlaneCenters
import EPIPaperIActualX1FiniteRosterOffMark

/-! The same E₀ marks as the original paper's X₀ coordinate-plane points. This compares *whole
arrows* from Spec K on the same original plane. No unidentified blow-up or divisor is assumed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open EPIPaperI.ActualPlaneChartZero (Poly₂ chartRing coordinateRatio dehomogenize)
open EPIPaperI.ActualPlaneChartZero.Reverse (toChart toChart_X toChart_C)
open EPIPaperI.ActualPlaneChartZero.NativeScheme (originalPlane affinePlane parameterization affineToAway)
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark (pointEval affineSpecAt originalPointX₀)
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

/-- Roster order of the original five-character indices: k=2j+i. -/
def originalCobleFinTenOrder : Fin 10 ≃ ActualE0PairIndex where
  toFun k := (⟨k.val % 2, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 2, by have h := k.isLt; omega⟩)
  invFun ij := ⟨2*ij.2.val + ij.1.val, by have := ij.1.isLt; have := ij.2.isLt; omega⟩
  left_inv k := by
    apply Fin.ext
    change 2*(k.val / 2) + k.val % 2 = k.val
    omega
  right_inv ij := by
    apply Prod.ext
    · apply Fin.ext
      change (2*ij.2.val + ij.1.val) % 2 = ij.1.val
      have := ij.1.isLt
      omega
    · apply Fin.ext
      change (2*ij.2.val + ij.1.val) / 2 = ij.2.val
      have := ij.1.isLt
      omega

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev a (i : ActualE0PairIndex) : K := EPI.Roster.embed K (EPI.Roster.model.left i)
private theorem ha (i : ActualE0PairIndex) : IsUnit (a K i) :=
  EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i

theorem originalCobleMarkedPlaneChartRead_scalar (i : ActualE0PairIndex) (c : K) :
    originalCobleMarkedPlaneChartRead K i (algebraMap K (Tgt0 K) c) = c := by
  let e := (actualAChartPointAt K (a K i) (ha K i)).toRingHom
  let x : Tgt0 K := algebraMap K (Tgt0 K) c
  let v : planeGrade K 0 := algebraMap K (planeGrade K 0) c
  have h₁ : originalCobleMarkedPlaneChartRead K i x = e (chartPullback K x) :=
    congrArg e (RingHom.congr_fun (literalY0AffineImageToNamedChart_factor K) x)
  have h₂ : chartPullback K x = chartPolynomial K v :=
    Away.lift_algebraMap (𝒜 := planeGrade K) (chartPolynomial K) (targetDenom K) v
  have hv : (v : SexticPlanePoly K) = MvPolynomial.C c := by
    change (v : SexticPlanePoly K) = algebraMap K (SexticPlanePoly K) c
    exact SetLike.GradeZero.coe_algebraMap (planeGrade K) c
  have hc : chartPolynomial K (MvPolynomial.C c) = algebraMap K (SrcA K) c :=
    MvPolynomial.eval₂Hom_C _ _ c
  exact h₁.trans ((congrArg e (h₂.trans ((congrArg (chartPolynomial K) hv).trans hc))).trans
    ((actualAChartPointAt K (a K i) (ha K i)).commutes c))

/-- Both evaluations agree on the same native polynomial chart after the
exact original coordinate comparison. -/
theorem originalCobleMarkedPlaneChartRead_over_old_chart (i : ActualE0PairIndex) :
    originalCobleMarkedPlaneChartRead K i =
      (pointEval (originalCobleMarkedPlaneCoordinate K i 0)
        (originalCobleMarkedPlaneCoordinate K i 1)).toRingHom.comp (dehomogenize K) := by
  let H : chartRing K →+* K := originalCobleMarkedPlaneChartRead K i
  let r := (pointEval (originalCobleMarkedPlaneCoordinate K i 0)
    (originalCobleMarkedPlaneCoordinate K i 1)).toRingHom
  have hc : H.comp (toChart K) = r := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change H (toChart K (MvPolynomial.C c)) = r (MvPolynomial.C c)
      exact (congrArg H (toChart_C K c)).trans
        ((originalCobleMarkedPlaneChartRead_scalar K i c).trans (MvPolynomial.aeval_C _ c).symm)
    · intro j
      change H (toChart K (MvPolynomial.X j)) = r (MvPolynomial.X j)
      have hr : r (MvPolynomial.X j) = originalCobleMarkedPlaneCoordinate K i j := by
        have h := MvPolynomial.aeval_X (R := K)
          (fun k : Fin 2 => if k = 0 then originalCobleMarkedPlaneCoordinate K i 0
            else originalCobleMarkedPlaneCoordinate K i 1) j
        refine h.trans ?_
        rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 from by decide) j with rfl | rfl <;> rfl
      exact (congrArg H (toChart_X K j)).trans
        ((originalCobleMarkedPlaneChartRead_coordinate K i j).trans hr.symm)
  apply RingHom.ext
  intro z
  have hz : toChart K (dehomogenize K z) = z :=
    RingHom.congr_fun (EPIPaperI.ActualPlaneChartZero.Equivalence.toChart_comp_dehomogenize K) z
  exact (congrArg H hz).symm.trans (RingHom.congr_fun hc (dehomogenize K z))

/-- At each original label, the marked arrow is exactly the old-plane arrow at its two original
Y₀ coordinates. -/
theorem originalCobleMarkedFieldPoint_old_plane (i : ActualE0PairIndex) :
    originalY0MarkedFieldPoint K i ≫ literalSexticOriginalQuotientToPlane K =
      originalPointX₀ (originalCobleMarkedPlaneCoordinate K i 0)
        (originalCobleMarkedPlaneCoordinate K i 1) := by
  let r := (pointEval (originalCobleMarkedPlaneCoordinate K i 0)
    (originalCobleMarkedPlaneCoordinate K i 1)).toRingHom
  let d := CommRingCat.ofHom (dehomogenize K)
  let l := Proj.awayι (planeGrade K) (planeY K 0) (planeY_grade K 0) Nat.zero_lt_one
  let b := CommRingCat.ofHom r
  have h : CommRingCat.ofHom (originalCobleMarkedPlaneChartRead K i) = d ≫ b := by
    apply CommRingCat.hom_ext
    exact originalCobleMarkedPlaneChartRead_over_old_chart K i
  calc
    _ = Spec.map (CommRingCat.ofHom (originalCobleMarkedPlaneChartRead K i)) ≫ l :=
      originalCobleMarkedPlaneChartRead_arrow K i
    _ = Spec.map (d ≫ b) ≫ l := congrArg (fun f => Spec.map f ≫ l) h
    _ = (Spec.map b ≫ Spec.map d) ≫ l := congrArg (fun t => t ≫ l) (Spec.map_comp d b)
    _ = Spec.map b ≫ (Spec.map d ≫ l) := Category.assoc _ _ _
    _ = _ := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
