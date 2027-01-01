import EPIPaperISexticOriginalCoblePlaneChartSexticKernel
import EPIPaperISexticOriginalQuotientPlaneClosed
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! On each actual standard affine of the original plane, the original
sextic ideal sheaf is the ideal of F/Yᵢ⁶ in that affine's actual structure
ring. This uses the genuine Q-to-plane closed immersion and cartesian
chart comparison; no equality of supports is substituted. -/
noncomputable section
namespace EPIPaperISexticProj

open HomogeneousLocalization AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev OriginalCoblePlaneChartSpec (i : Fin 3) := Spec (CommRingCat.of (PlaneChart K i))

abbrev originalCoblePlaneChartSpecInclusion (i : Fin 3) :
    OriginalCoblePlaneChartSpec K i ⟶ Proj (planeGrade K) :=
  Proj.awayι (planeGrade K) (planeY K i) (planeY_grade K i) Nat.zero_lt_one

def originalCoblePlaneChartSexticGlobal (i : Fin 3) :
    Γ(OriginalCoblePlaneChartSpec K i, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (PlaneChart K i))).inv
    (originalCoblePlaneChartSextic K i)

theorem originalCoblePlaneSexticIdealOnSpecChart (i : Fin 3) :
    (literalSexticOriginalQuotientToPlane K).ker.comap (originalCoblePlaneChartSpecInclusion K i) =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.singleton
        (originalCoblePlaneChartSexticGlobal K i))) := by
  let q := literalSexticOriginalQuotientToPlane K
  let j := originalCoblePlaneChartSpecInclusion K i
  let s := literalSexticOriginalQuotientStdMap K (planeY K i)
  let e := (literalSexticOriginalQuotientStd_isPullback K (planeY K i)
    (planeY_grade K i) Nat.zero_lt_one).isoPullback
  let _ : IsClosedImmersion q := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  have he : e.hom ≫ pullback.fst j q = s :=
    (literalSexticOriginalQuotientStd_isPullback K (planeY K i)
      (planeY_grade K i) Nat.zero_lt_one).isoPullback_hom_fst
  let R := CommRingCat.of (PlaneChart K i)
  let φ := CommRingCat.ofHom (literalSexticGradedChartQuotient K i)
  have hs : s = Spec.map φ := rfl
  calc
    q.ker.comap j = (pullback.fst j q).ker :=
      (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion q j).symm
    _ = (e.hom ≫ pullback.fst j q).ker :=
      (Scheme.Hom.ker_comp_of_isIso e.hom (pullback.fst j q)).symm
    _ = (Spec.map φ).ker := congrArg (fun f => f.ker) (he.trans hs)
    _ = Scheme.IdealSheafData.ofIdealTop
        (((literalSexticGradedChartQuotient K i).ker).map (Scheme.ΓSpecIso R).inv.hom) :=
      Scheme.Hom.ker_Spec_map φ
    _ = _ := by
      change Scheme.IdealSheafData.ofIdealTop
          (((literalSexticGradedChartQuotient K i).ker).map (Scheme.ΓSpecIso R).inv.hom) =
        Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.singleton
          ((Scheme.ΓSpecIso R).inv (originalCoblePlaneChartSextic K i))))
      rw [originalCoblePlaneChartSextic_kernel K i, Ideal.map_span, Set.image_singleton]
      rfl

end EPIPaperISexticProj
