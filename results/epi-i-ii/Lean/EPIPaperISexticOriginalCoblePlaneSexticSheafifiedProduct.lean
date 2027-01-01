import EPIPaperISexticOriginalCoblePlaneSexticRawProduct
import EPISchemeNativePreimageGlue
import EPIPaperISexticOriginalPlaneStandardCover

/-! An actual sheafified I_Q·O(d) section on an original plane open
has a preimage under the original F. We first refine the defining
covering sieve to actual chart affine images. -/
noncomputable section
namespace EPIPaperISexticProj

open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.SchemeActualIdealTimesModule EPI.SchemeNativePreimageGlue
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalCoblePlaneSexticMul_product_preimage (d : ℕ) (hd : d ≤ 6)
    (V : (Proj (planeGrade K)).Opens)
    (s : Γ((idealTimesModule (literalSexticOriginalQuotientToPlane K).ker
      (Proj.twistingSheaf (planeGrade K) (d : ℤ))).toSheafOfModules, V)) :
    ∃ t, (originalCoblePlaneSexticMulToPositive K d hd).app V t =
      Scheme.Modules.Hom.app (X := Proj (planeGrade K))
        (inclusion (literalSexticOriginalQuotientToPlane K).ker
          (Proj.twistingSheaf (planeGrade K) (d : ℤ))) V s := by
  let Y := Proj (planeGrade K)
  let M := Proj.twistingSheaf (planeGrade K) (d : ℤ)
  let I := (literalSexticOriginalQuotientToPlane K).ker
  let N := sectionProductPresheaf I M
  let q := originalCoblePlaneSexticMulToPositive K d hd
  let z : Γ(M, V) := Scheme.Modules.Hom.app (X := Y) (inclusion I M) V s
  have hz : z ∈ N.sheafify.toSubmodule.obj (op V) := s.property
  obtain ⟨S, hS, hRaw⟩ := N.mem_sheafify_iff.mp hz
  let T := Presheaf.imageSieve q.mapPresheaf z
  have hT : T ∈ Opens.grothendieckTopology Y V := by
    intro x hx
    obtain ⟨W, f, hf, hxW⟩ := hS x hx
    have hxSup : x ∈ (⨆ i : Fin 3, originalCobleSexticBasicOpen K i) :=
      (literalSexticOriginalPlane_standardCover K).ge (Set.mem_univ x)
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxSup
    let U := originalCobleSexticBasicOpen K i
    let y : U.toScheme := ⟨x,hxi⟩
    have hy : y ∈ U.ι ⁻¹ᵁ W := hxW
    obtain ⟨_, ⟨A, hA, rfl⟩, hyA, hA_le⟩ :=
      U.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hy (U.ι ⁻¹ᵁ W).is_open'
    let A' : (OriginalCobleSexticBasicOpenScheme K i).affineOpens := ⟨A,hA⟩
    let B := originalCoblePlaneChartAffineImage K i A'
    have hBW : B ≤ W :=
      (U.ι.image_mono hA_le).trans (U.ι.image_preimage_le W)
    let g : B ⟶ W := homOfLE hBW
    have hg : S (g ≫ f) := S.downward_closed hf g
    have hB : x ∈ B := ⟨y,hyA,rfl⟩
    have hBraw : M.presheaf.map (g ≫ f).op z ∈ N.obj (op B) := hRaw (g ≫ f) hg
    obtain ⟨v,hv⟩ := originalCoblePlaneSexticMul_raw_product_preimage K i d hd A'
      (M.presheaf.map (g ≫ f).op z) hBraw
    exact ⟨B,g ≫ f,⟨v,hv⟩,hB⟩
  exact native_exists_app_eq_of_covering_preimages q
    (originalCoblePlaneSexticMulToPositive_app_injective K d hd) V T hT z
    (fun _ _ hf => hf)

end EPIPaperISexticProj
