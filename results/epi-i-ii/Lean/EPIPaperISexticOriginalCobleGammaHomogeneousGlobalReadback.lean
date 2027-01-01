import EPIPaperISexticOriginalCobleGammaTwistGlobalMap
import EPIPaperISexticOriginalCobleHomogeneousFractionAllCharts
import EPIPaperISexticOriginalBoundedHomogeneousDescent

/-! The actual original native Γ twist map takes each homogeneous plane
section, not just the three coordinate powers, to its literal binary
substitution. The actual chart rings and their section maps are the
already proved original ones. Thus the exact k=0 homogeneous descent
has its native sheaf-global-sections readback, not a new model. -/
noncomputable section
namespace EPI.ProjHomogeneousSectionFrame
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v

theorem original_homogeneous_numerator_frame_on_subopen
    {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {D d : ℕ} {f : A} (hf : f ∈ 𝒜 D)
    (n : ℕ) (p : A) (hp : p ∈ 𝒜 d) (hd : n • D = d)
    (V : (Proj 𝒜).Opens) (hV : V ≤ Proj.basicOpen 𝒜 f) :
    homogeneousFrame 𝒜 p hp V =
      ((Proj 𝒜).presheaf.map (homOfLE hV).op
        (Proj.awayToSection 𝒜 f (Away.mk 𝒜 hf n p (hd.symm ▸ hp)))) •
      homogeneousFrame 𝒜 (f^n) (hd ▸ SetLike.pow_mem_graded n hf) V := by
  let a := Proj.awayToSection 𝒜 f (Away.mk 𝒜 hf n p (hd.symm ▸ hp))
  let c := (Proj 𝒜).presheaf.map (homOfLE hV).op a
  let hF : f^n ∈ 𝒜 d := hd ▸ SetLike.pow_mem_graded n hf
  change homogeneousFrame 𝒜 p hp V = c • homogeneousFrame 𝒜 (f^n) hF V
  apply Proj.twistingSheaf.ext
  intro x
  let _ := x.val.isPrime
  let s : x.val.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨f^n,fun h => hV x.property (x.val.isPrime.mem_of_pow_mem n h)⟩
  let z : Proj.basicOpen 𝒜 f := ⟨x.val,hV x.property⟩
  have hc : (c.val x).val = Localization.mk p s := by
    change (a.val z).val = _
    exact Proj.val_awayToSection_mk_apply (𝒜 := 𝒜) hf n p (hd.symm ▸ hp) z
  have hP : (homogeneousFrame 𝒜 p hp V).val x = Localization.mk p 1 :=
    Proj.toTwistingSheaf_apply_apply (𝒜 := 𝒜) rfl V ⟨p,hp⟩ x
  have hP' : (homogeneousFrame 𝒜 (f^n) hF V).val x = Localization.mk (f^n) 1 :=
    Proj.toTwistingSheaf_apply_apply (𝒜 := 𝒜) rfl V ⟨f^n,hF⟩ x
  rw [Proj.twistingSheaf.smul_apply,hP,hc,hP',Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp [s,mul_comm]

end EPI.ProjHomogeneousSectionFrame

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules HomogeneousLocalization
open EPI.ProjHomogeneousSectionFrame
open scoped AlgebraicGeometry OriginalANormalizationActions
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

theorem original_coble_GammaTwistLocalMap_on_homogeneous_form
    (n : ℕ) (p : ↥(planeGrade K n)) (i : Fin 3)
    (V : (Proj (planeGrade K)).Opens) (hi : V ≤ literalGammaPlaneOpen K i) :
    gammaTwistLocalMap K i n hi (homogeneousFrame (planeGrade K) p.val p.property V) =
      homogeneousFrame (grade K) (literalSexticSubstitution K p.val)
        (literalSexticSubstitution_homogeneous K n p.val p.property)
        ((literalSexticOriginalToPlane K) ⁻¹ᵁ V) := by
  let ν := literalSexticOriginalToPlane K
  let W := literalGammaPlaneOpen K i
  let U := literalGammaSourceOpen K i
  let hVi : ν ⁻¹ᵁ V ≤ U :=
    (((Opens.map ν.base).map (homOfLE hi)).le).trans (literalSexticOriginalToPlane_full_preimage K i).le
  have h₁ : n • (1 : ℕ) = n := by rw [Nat.nsmul_eq_mul,Nat.mul_one]
  have h₆ : n • (6 : ℕ) = 6*n := by rw [Nat.nsmul_eq_mul,Nat.mul_comm]
  let hp : p.val ∈ planeGrade K (n • (1 : ℕ)) := h₁.symm ▸ p.property
  let hΦ : literalSexticSubstitution K p.val ∈ grade K (n • (6 : ℕ)) :=
    h₆.symm ▸ literalSexticSubstitution_homogeneous K n p.val p.property
  let a := Away.mk (planeGrade K) (planeY_grade K i) n p.val hp
  let b := Away.mk (grade K) (forms_grade K i) n (literalSexticSubstitution K p.val) hΦ
  let P := Proj.awayToSection (planeGrade K) (planeY K i)
  let Q := Proj.awayToSection (grade K) (forms K i)
  let R := (Proj (planeGrade K)).presheaf.map (homOfLE hi).op
  let S := (Proj (grade K)).presheaf.map (homOfLE hVi).op
  let c := R.hom (P.hom a)
  let d := S.hom (Q.hom b)
  have hT : homogeneousFrame (planeGrade K) p.val p.property V =
      c • gammaTargetCoordinateFrame K i n V :=
    original_homogeneous_numerator_frame_on_subopen (planeGrade K)
      (planeY_grade K i) n p.val p.property h₁ V hi
  have hS : homogeneousFrame (grade K) (literalSexticSubstitution K p.val)
      (literalSexticSubstitution_homogeneous K n p.val p.property) (ν ⁻¹ᵁ V) =
      d • originalCobleSexticSourcePowerFrame K i n (ν ⁻¹ᵁ V) :=
    original_homogeneous_numerator_frame_on_subopen (grade K)
      (forms_grade K i) n (literalSexticSubstitution K p.val)
      (literalSexticSubstitution_homogeneous K n p.val p.property) h₆ (ν ⁻¹ᵁ V) hVi
  have hC : (ν.app V).hom c = d := by
    have hc : R ≫ ν.app V =
        ν.appLE W U (literalGamma_sourceChart_le_planePreimage K i) ≫ S := by
      rw [Scheme.Hom.app_eq_appLE,Scheme.Hom.map_appLE,Scheme.Hom.appLE_map]
    have hc₁ := congrArg
      (fun r : Γ(Proj (planeGrade K),W) ⟶ Γ(Proj (grade K),ν ⁻¹ᵁ V) =>
        r.hom (P.hom a)) hc
    have hc₂ := congrArg
      (fun r : CommRingCat.of (PlaneChart K i) ⟶ Γ(Proj (grade K),U) => r.hom a)
        (literalGamma_plane_actual_chart_sections_comp K i)
    have hFrac : literalPullback K i a = b :=
      original_coble_actual_homogeneous_fraction_in_all_three_charts K i n p hp hΦ
    exact hc₁.trans (congrArg S.hom (hc₂.trans (congrArg Q.hom hFrac)))
  rw [hT,_root_.map_smul,gammaTwistLocalMap_targetFrame,hS]
  change (ν.app V).hom c • originalCobleSexticSourcePowerFrame K i n (ν ⁻¹ᵁ V) =
    d • originalCobleSexticSourcePowerFrame K i n (ν ⁻¹ᵁ V)
  rw [hC]

theorem original_coble_GammaTwistGlobalMap_on_homogeneous_form
    (n : ℕ) (p : ↥(planeGrade K n)) :
    (originalGammaTwistGlobalMap K n).app ⊤
      (homogeneousFrame (planeGrade K) p.val p.property ⊤) =
      homogeneousFrame (grade K) (literalSexticSubstitution K p.val)
        (literalSexticSubstitution_homogeneous K n p.val p.property)
        ((literalSexticOriginalToPlane K) ⁻¹ᵁ ⊤) := by
  let Y := Proj (planeGrade K)
  let M := gammaTargetTwist K n
  let N := gammaPushedTwist K n
  let f := originalGammaTwistGlobalMap K n
  let q := literalSexticSubstitutionOnGrade K n p
  let s := homogeneousFrame (planeGrade K) p.val p.property (⊤ : Y.Opens)
  let t : Γ(N,⊤) := homogeneousFrame (grade K) q.val q.property
    ((literalSexticOriginalToPlane K) ⁻¹ᵁ ⊤)
  let U := literalGammaPlaneOpen K
  let a (i : Fin 3) : U i ⟶ ⊤ := (U i).leTop
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) := ⟨N.presheaf,N.isSheaf⟩
  change f.app ⊤ s = t
  apply F.eq_of_locally_eq' U ⊤ a (originalGammaPlaneChartCover K).ge
  intro i
  have h₁ : N.presheaf.map (a i).op (f.app ⊤ s) =
      f.app (U i) (M.presheaf.map (a i).op s) :=
    (ConcreteCategory.congr_hom (f.mapPresheaf.naturality (a i).op) s).symm
  have hR : M.presheaf.map (a i).op s = homogeneousFrame (planeGrade K) p.val p.property (U i) :=
    homogeneousFrame_restrict (planeGrade K) p.property (a i)
  have hS : N.presheaf.map (a i).op t =
      homogeneousFrame (grade K) q.val q.property ((literalSexticOriginalToPlane K) ⁻¹ᵁ U i) :=
    homogeneousFrame_restrict (grade K) q.property ((Opens.map (literalSexticOriginalToPlane K).base).map (a i))
  exact h₁.trans ((congrArg (f.app (U i)).hom hR).trans
    ((originalGammaTwistGlobalMap_on_chart K i n (U i) le_rfl _).trans
      ((original_coble_GammaTwistLocalMap_on_homogeneous_form K n p i (U i) le_rfl).trans hS.symm)))

variable [CharZero K] [IsAlgClosed K]
theorem original_coble_native_homogeneous_descent_of_equal_pairs
    (n : ℕ) (G : OriginalAVeroneseNumerator K n)
    (h : ∀ i : ActualE0PairIndex,
      originalOrderedABranchRead K (false,i) (originalAVeroneseFraction K n G) =
      originalOrderedABranchRead K (true,i) (originalAVeroneseFraction K n G)) :
    ∃ p : ↥(planeGrade K n),
      literalSexticSubstitutionOnGrade K n p = G ∧
      (originalGammaTwistGlobalMap K n).app ⊤
        (homogeneousFrame (planeGrade K) p.val p.property ⊤) =
        homogeneousFrame (grade K) G.val G.property ((literalSexticOriginalToPlane K) ⁻¹ᵁ ⊤) := by
  obtain ⟨p,hp⟩ := originalSextic_homogeneous_descent_of_equal_pairs K n G h
  have hFrame := congrArg (fun Q : OriginalAVeroneseNumerator K n =>
    homogeneousFrame (grade K) Q.val Q.property ((literalSexticOriginalToPlane K) ⁻¹ᵁ ⊤)) hp
  exact ⟨p,hp,(original_coble_GammaTwistGlobalMap_on_homogeneous_form K n p).trans hFrame⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
