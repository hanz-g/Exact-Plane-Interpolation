import EPIPaperISexticOriginalFullPreimage
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! Finiteness of the actual three target-chart base changes of the
already glued original sextic map, not simply of three source pieces.
The target cover and global local-at-target step are separate. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

abbrev literalSexticOriginalPlaneChartMap (i : Fin 3) :
    Spec (CommRingCat.of (FormChart K i)) ⟶ Spec (CommRingCat.of (PlaneChart K i)) :=
  Spec.map (CommRingCat.ofHom (literalPullback K i))

theorem literalSexticOriginalPlaneChartMap_isFinite (i : Fin 3) :
    IsFinite (literalSexticOriginalPlaneChartMap K i) := by
  let φ : CommRingCat.of (PlaneChart K i) ⟶ CommRingCat.of (FormChart K i) :=
    CommRingCat.ofHom (literalPullback K i)
  have h : φ.hom.Finite := by
    change (literalPullback K i).Finite
    exact literal_chart_ring_finite K i
  exact (IsFinite.SpecMap_iff φ).mpr h

theorem literalSexticOriginalPlaneChart_isPullback (i : Fin 3) :
    IsPullback (literalSexticOriginalPlaneChartMap K i)
      (literalSourceChartInclusion K i) (literalSexticOriginalPlaneInclusion K i)
      (literalSexticOriginalToPlane K) := by
  let s := literalSourceChartInclusion K i
  let p := literalSexticOriginalPlaneInclusion K i
  let f := literalSexticOriginalToPlane K
  let g := literalSexticOriginalPlaneChartMap K i
  let _ : IsOpenImmersion s := literalSourceChartInclusion_isOpenImmersion K i
  let _ : IsOpenImmersion p :=
    inferInstanceAs (IsOpenImmersion (Proj.awayι (planeGrade K) (planeY K i)
      (planeY_grade K i) Nat.zero_lt_one))
  have hcomm : s ≫ f = g ≫ p := literalSexticOriginalToPlane_chart K i
  have hpre : f ⁻¹ᵁ p.opensRange = s.opensRange := by
    change f ⁻¹ᵁ (Proj.awayι (planeGrade K) (planeY K i)
      (planeY_grade K i) Nat.zero_lt_one).opensRange =
      (Proj.awayι (grade K) (forms K i) (forms_grade K i) (by decide : 0 < (6 : ℕ))).opensRange
    rw [Proj.opensRange_awayι, Proj.opensRange_awayι]
    exact literalSexticOriginalToPlane_full_preimage K i
  exact IsOpenImmersion.isPullback g s p f hcomm hpre

theorem literalSexticOriginalPlaneChart_baseChange_isFinite (i : Fin 3) :
    IsFinite (pullback.snd (literalSexticOriginalToPlane K)
      (literalSexticOriginalPlaneInclusion K i)) := by
  let h := (literalSexticOriginalPlaneChart_isPullback K i).flip
  let _ : IsFinite (literalSexticOriginalPlaneChartMap K i) :=
    literalSexticOriginalPlaneChartMap_isFinite K i
  have hm : IsFinite (h.isoPullback.inv ≫ literalSexticOriginalPlaneChartMap K i) :=
    inferInstance
  exact (congrArg (fun f => IsFinite f) h.isoPullback_inv_snd).mp hm

end EPIPaperISexticProj
