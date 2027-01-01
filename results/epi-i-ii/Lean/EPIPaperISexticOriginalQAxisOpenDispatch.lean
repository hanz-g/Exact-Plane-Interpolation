import EPIPaperISexticOriginalAbsoluteStandardOpens
import EPIPaperISexticOriginalImplicitEquation

/-! The actual three standard opens of the same homogeneous quotient.
Away from Y₀, precisely one of Y₁ and Y₂ is inverted. This is a genuine
open-case splitter, before identifying the individual axis points. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace EPIPaperISexticProj
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem originalY0SpecInclusion_hits
    (x : LiteralSexticQuotientProj K) (hx : x ∈ literalSexticQuotientY0Open K) :
    ∃ p : Spec (CommRingCat.of (AffineImageRing K)), originalY0SpecInclusion K p = x := by
  let U := literalSexticQuotientY0Open K
  let e := literalSexticQuotientY0ChartIso K
  let z : U.toScheme := ⟨x, hx⟩
  refine ⟨e.hom z, ?_⟩
  have h : e.inv (e.hom z) = z :=
    (Scheme.Hom.comp_apply e.hom e.inv z).symm.trans
      (congrArg (fun f : U.toScheme ⟶ U.toScheme => f z) e.hom_inv_id)
  change U.ι (e.inv (e.hom z)) = x
  exact congrArg U.ι h

private theorem originalAxisEquation_mod_Y0 (J : Ideal (SexticPlanePoly K))
    (hF : literalSexticImplicitEquation K ∈ J) (h0 : planeY K 0 ∈ J) :
    (planeY K 1)^2 * (planeY K 2)^4 ∈ J := by
  let y := planeY K 0
  let s := planeY K 1
  let t := planeY K 2
  let w : SexticPlanePoly K :=
    62742241*s^5 + t^5 - 64825464*y*s^3*t + 2083136*y^2*s*t^2 + 5277319168*y^5
  have hw : y * w ∈ J := J.mul_mem_right w h0
  have he : s^2 * t^4 = literalSexticImplicitEquation K + y*w := by
    change s^2*t^4 = (s^2*t^4 - 62742241*y*s^5 - y*t^5 +
      64825464*y^2*s^3*t - 2083136*y^3*s*t^2 - 5277319168*y^6) + y*w
    dsimp only [w]
    ring
  change s^2*t^4 ∈ J
  rw [he]
  exact J.add_mem hF hw

theorem originalQOffY0_axisOpenCases (x : LiteralSexticQuotientProj K)
    (h0 : x ∉ literalSexticQuotientY0Open K) :
    (x ∈ literalOriginalAbsStdOpen K 1 ∧ x ∉ literalOriginalAbsStdOpen K 2) ∨
      (x ∈ literalOriginalAbsStdOpen K 2 ∧ x ∉ literalOriginalAbsStdOpen K 1) := by
  classical
  let q := (literalSexticGradedQuotientHom K).toRingHom
  let z : ProjectiveSpectrum (literalSexticQuotientPiece K) := x
  let I : Ideal (SexticLiteralQuot K) := z.asHomogeneousIdeal.toIdeal
  let _ : I.IsPrime := z.isPrime
  let J : Ideal (SexticPlanePoly K) := I.comap q
  have hJ : J.IsPrime := Ideal.IsPrime.comap q
  have hopen (i : Fin 3) : x ∈ literalOriginalAbsStdOpen K i ↔ planeY K i ∉ J := Iff.rfl
  have h0' : planeY K 0 ∈ J := not_not.mp (fun h => h0 ((hopen 0).mpr h))
  have hF : literalSexticImplicitEquation K ∈ J := by
    change q (literalSexticImplicitEquation K) ∈ I
    have hs : q (literalSexticImplicitEquation K) = 0 := by
      change Ideal.Quotient.mk (literalSexticProjectiveIdeal K)
        (literalSexticImplicitEquation K) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (literalSexticImplicitEquation_mem K)
    rw [hs]
    exact I.zero_mem
  have haxis : planeY K 1 ∈ J ∨ planeY K 2 ∈ J :=
    (hJ.mul_mem_iff_mem_or_mem.mp (originalAxisEquation_mod_Y0 K J hF h0')).imp
      (hJ.mem_of_pow_mem 2) (hJ.mem_of_pow_mem 4)
  have hm : x ∈ ⨆ i : Fin 3, literalOriginalAbsStdOpen K i :=
    (literalOriginalAbsStdCover K).ge (Set.mem_univ x)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hm
  rcases ((show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i) with rfl | rfl | rfl
  · exact (h0 hi).elim
  · exact Or.inl ⟨hi, fun h => (hopen 2).mp h (haxis.resolve_left ((hopen 1).mp hi))⟩
  · exact Or.inr ⟨hi, fun h => (hopen 1).mp h (haxis.resolve_right ((hopen 2).mp hi))⟩

end EPIPaperISexticProj
