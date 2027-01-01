import EPIPaperISexticOriginalCoblePlaneSexticMulToPositive
import EPIPaperISexticOriginalCoblePlaneSexticIdealAmbientImage
import EPISchemeActualIdealTimesModule
import TauCeti.AlgebraicGeometry.Modules.Sections

/-! Every raw generator, and hence every raw product section, on the
true ambient image of an affine chart open lifts through the same F
multiplication. Sheafification and globalization are separate. -/
noncomputable section
namespace EPIPaperISexticProj

open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev originalCoblePlaneChartAffineImage (i : Fin 3)
    (U : (OriginalCobleSexticBasicOpenScheme K i).affineOpens) :
    (Proj (planeGrade K)).Opens :=
  (originalCobleSexticBasicOpen K i).ι ''ᵁ U.val

private theorem combine_scalar {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (f b c a : R) (w : M) (h : a = f * b) :
    (b*c) • (f • w) = a • (c • w) := by
  rw [smul_smul, smul_smul, h]
  exact congrArg (fun z : R => z • w)
    (show (b*c)*f = (f*b)*c from by ac_rfl)

/-- The product a·s of an actual original ideal section with an actual
twisting section lifts through F on the exact same open. -/
theorem originalCoblePlaneSexticMul_generator_preimage (i : Fin 3) (d : ℕ) (hd : d ≤ 6)
    (U : (OriginalCobleSexticBasicOpenScheme K i).affineOpens)
    (a : Γ(Proj (planeGrade K), originalCoblePlaneChartAffineImage K i U))
    (ha : a ∈ (literalSexticOriginalQuotientToPlane K).ker.sections
      (originalCoblePlaneChartAffineImage K i U))
    (s : Γ(Proj.twistingSheaf (planeGrade K) (d : ℤ), originalCoblePlaneChartAffineImage K i U)) :
    ∃ t, (originalCoblePlaneSexticMulToPositive K d hd).app
      (originalCoblePlaneChartAffineImage K i U) t = a • s := by
  let V := originalCoblePlaneChartAffineImage K i U
  let hV : V ≤ originalCoblePlaneFrameOpen K i := (originalCobleSexticBasicOpen K i).ι_image_le U.val
  let m := originalCoblePlaneSexticMulToPositive K d hd
  let f := originalCoblePlaneSexticCoefficientOn K i V hV
  let c := originalCoblePlaneFrameOn_coefficient K i d V hV s
  let w := originalCoblePositiveFrameOn K i d V hV
  let v := originalCobleNegativeFrameOn K i (6-d) V hV
  have hI : (literalSexticOriginalQuotientToPlane K).ker.sections V =
      Ideal.span (Set.singleton f) := originalCoblePlaneSexticIdeal_sections_on_chart_image K i U
  have ha' : a ∈ Ideal.span (Set.singleton f) := by rwa [← hI]
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp ha'
  have hW : c • w = s := originalCoblePlaneFrameOn_reconstruct K i d V hV s
  have hF : m.app V v = f • w := originalCoblePlaneSexticMulToPositive_frame K i d hd V hV
  refine ⟨(b*c) • v, ?_⟩
  calc
    _ = (b*c) • m.app V v := m.app_smul (b*c) v
    _ = (b*c) • (f • w) := congrArg (fun z : Γ(Proj.twistingSheaf (planeGrade K) (d : ℤ), V) =>
      (b*c) • z) hF
    _ = a • (c • w) := combine_scalar f b c a w hb
    _ = a • s := congrArg (fun z : Γ(Proj.twistingSheaf (planeGrade K) (d : ℤ), V) => a • z) hW

theorem originalCoblePlaneSexticMul_raw_product_preimage (i : Fin 3) (d : ℕ) (hd : d ≤ 6)
    (U : (OriginalCobleSexticBasicOpenScheme K i).affineOpens)
    (s : Γ(Proj.twistingSheaf (planeGrade K) (d : ℤ), originalCoblePlaneChartAffineImage K i U))
    (hs : s ∈ (sectionProductPresheaf (literalSexticOriginalQuotientToPlane K).ker
      (Proj.twistingSheaf (planeGrade K) (d : ℤ))).obj (op (originalCoblePlaneChartAffineImage K i U))) :
    ∃ t, (originalCoblePlaneSexticMulToPositive K d hd).app (originalCoblePlaneChartAffineImage K i U) t = s := by
  let V := originalCoblePlaneChartAffineImage K i U
  let I := (literalSexticOriginalQuotientToPlane K).ker
  let M := Proj.twistingSheaf (planeGrade K) (d : ℤ)
  let q := originalCoblePlaneSexticMulToPositive K d hd
  have hg : productGenerators I M V ⊆ Set.range (q.app V) := by
    rintro z ⟨a,ha,s',rfl⟩
    exact originalCoblePlaneSexticMul_generator_preimage K i d hd U a ha s'
  have hs' : s ∈ Submodule.span Γ(Proj (planeGrade K), V) (productGenerators I M V) := hs
  exact q.exists_app_eq_of_mem_span hg hs'

end EPIPaperISexticProj
