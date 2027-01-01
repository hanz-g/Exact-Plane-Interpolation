import EPIPaperISexticOriginalCoblePlaneSexticIdealSheafCharts
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Localization.Away.Basic

/-! On the exact original Spec chart of the plane, the actual coefficient
F/Yᵢ⁶ generates a regular principal ideal on each nonempty affine subopen.
This route does not use a twisting-frame or any substitute quotient. -/
noncomputable section
namespace EPIPaperISexticProj

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
private theorem original_planeY_nonzero (i : Fin 3) : planeY K i ≠ 0 :=
  MvPolynomial.X_ne_zero i

omit [CharZero K] in
/-- The actual standard-chart sextic coefficient has nonzero numerator,
and its denominators are powers of the same nonzero standard coordinate. -/
theorem originalCoblePlaneChartSextic_ne_zero (i : Fin 3) :
    originalCoblePlaneChartSextic K i ≠ 0 := by
  intro h
  have hv := congrArg (fun z : PlaneChart K i => z.val) h
  rw [HomogeneousLocalization.val_zero] at hv
  let d : Submonoid.powers (planeY K i) := ⟨(planeY K i) ^ 6, ⟨6,rfl⟩⟩
  have hval : (originalCoblePlaneChartSextic K i).val =
      Localization.mk (literalSexticImplicitEquation K) d := rfl
  have hzero : IsLocalization.mk' (Localization.Away (planeY K i))
      (literalSexticImplicitEquation K) d = 0 :=
    (Localization.mk_eq_mk'_apply (literalSexticImplicitEquation K) d).symm.trans
      (hval.symm.trans hv)
  obtain ⟨s,hs⟩ := (IsLocalization.mk'_eq_zero_iff _ d).mp hzero
  rcases mul_eq_zero.mp hs with h0 | hF
  · obtain ⟨n,hn⟩ := s.property
    exact pow_ne_zero n (original_planeY_nonzero K i) (hn.trans h0)
  · exact literalSexticImplicitEquation_ne_zero K hF

omit [CharZero K] in
private theorem planeChart_domain (i : Fin 3) : IsDomain (PlaneChart K i) := by
  let L := Localization.Away (planeY K i)
  let _ : IsDomain L := IsLocalization.Away.isDomain L (original_planeY_nonzero K i)
  exact Function.Injective.isDomain (algebraMap (PlaneChart K i) L)
    (HomogeneousLocalization.val_injective (𝒜 := planeGrade K)
      (Submonoid.powers (planeY K i)))

/-- The known real sextic ideal restricts to the span of the restriction
of its actual homogeneous-localization coefficient, and that coefficient is regular. -/
theorem originalCoblePlaneChartSextic_regular_principal_on_affine (i : Fin 3)
    (A : (OriginalCoblePlaneChartSpec K i).affineOpens) [Nonempty A.val] :
    let X := OriginalCoblePlaneChartSpec K i
    let a : Γ(X,A.val) :=
      X.presheaf.map (homOfLE (le_top : A.val ≤ ⊤)).op
        (originalCoblePlaneChartSexticGlobal K i)
    IsRegular a ∧
      (((literalSexticOriginalQuotientToPlane K).ker).comap
        (originalCoblePlaneChartSpecInclusion K i)).ideal A =
        Ideal.span (Set.singleton a) := by
  let R := CommRingCat.of (PlaneChart K i)
  let X := OriginalCoblePlaneChartSpec K i
  let e := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  let ρ := X.presheaf.map (homOfLE (le_top : A.val ≤ ⊤)).op
  let _ : IsDomain (PlaneChart K i) := planeChart_domain K i
  let _ : IsIntegral X := (inferInstance : IsIntegral (Spec R))
  let _ : IsDomain Γ(X,A.val) := IsIntegral.component_integral (X := X) A.val
  have hF : originalCoblePlaneChartSexticGlobal K i ≠ 0 := by
    change e (originalCoblePlaneChartSextic K i) ≠ 0
    intro h
    exact originalCoblePlaneChartSextic_ne_zero K i (e.injective (h.trans (map_zero e).symm))
  have hinj : Function.Injective ρ :=
    AlgebraicGeometry.map_injective_of_isIntegral X (homOfLE (le_top : A.val ≤ ⊤))
  have hreg : IsRegular (ρ (originalCoblePlaneChartSexticGlobal K i)) := by
    apply IsRegular.of_ne_zero
    intro h
    exact hF (hinj (h.trans (map_zero ρ.hom).symm))
  refine ⟨hreg,?_⟩
  rw [originalCoblePlaneSexticIdealOnSpecChart, ofIdealTop_ideal, Ideal.map_span]
  exact congrArg _ (Set.image_singleton (f := ρ.hom)
    (a := originalCoblePlaneChartSexticGlobal K i))

end EPIPaperISexticProj
