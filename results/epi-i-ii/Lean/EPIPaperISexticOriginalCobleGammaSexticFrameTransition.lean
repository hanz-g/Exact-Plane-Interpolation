import EPIProjHomogeneousSectionFrame
import EPIPaperISexticOriginalCobleGammaPlaneChartRatios
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Pointwise localizations establish the transition of the actual
degree-6d frames on the same three source opens of the original
sextic map. The transition is the old homogeneous form ratio^d. -/
noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
open EPI.ProjHomogeneousSectionFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v

namespace EPI.ProjHomogeneousSectionFrame
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem homogeneousPower_degree {D : ℕ} {f : A} (hf : f ∈ 𝒜 D) (d : ℕ) :
    f^d ∈ 𝒜 (D*d) := by
  rw [Nat.mul_comm D d]
  exact SetLike.pow_mem_graded d hf

theorem homogeneousFrame_restrict {D : ℕ} {f : A} (hf : f ∈ 𝒜 D)
    {U V : (Proj 𝒜).Opens} (i : V ⟶ U) :
    (Proj.twistingSheaf 𝒜 (D : ℤ)).presheaf.map i.op (homogeneousFrame 𝒜 f hf U) =
      homogeneousFrame 𝒜 f hf V :=
  Proj.res_toTwistingSheaf rfl i ⟨f,hf⟩

theorem homogeneousPower_frame_transition {D : ℕ} {f g : A}
    (hf : f ∈ 𝒜 D) (hg : g ∈ 𝒜 D) (n : ℕ)
    (V : (Proj 𝒜).Opens) (hi : V ≤ Proj.basicOpen 𝒜 f) :
    let a := Proj.awayToSection 𝒜 f (Away.mk 𝒜 hf 1 g (by simpa only [one_nsmul] using hg))
    homogeneousFrame 𝒜 (g^n) (homogeneousPower_degree 𝒜 hg n) V =
      (((Proj 𝒜).presheaf.map (homOfLE hi).op a)^n) •
        homogeneousFrame 𝒜 (f^n) (homogeneousPower_degree 𝒜 hf n) V := by
  intro a
  let c := (Proj 𝒜).presheaf.map (homOfLE hi).op a
  apply Proj.twistingSheaf.ext
  intro x
  let _ := x.val.isPrime
  let s : x.val.asHomogeneousIdeal.toIdeal.primeCompl := ⟨f,hi x.property⟩
  let z : Proj.basicOpen 𝒜 f := ⟨x.val,hi x.property⟩
  have hc : (c.val x).val = Localization.mk g s := by
    change (a.val z).val = _
    simpa only [pow_one,s] using
      (Proj.val_awayToSection_mk_apply (𝒜 := 𝒜) hf 1 g
        (by simpa only [one_nsmul] using hg) z)
  have hp : (((c^n).val x).val) = (Localization.mk g s)^n :=
    (congrArg (fun y => y.val) (Proj.pow_apply 𝒜 c x n)).trans
      ((HomogeneousLocalization.val_pow _ _).trans (congrArg (fun y => y^n) hc))
  have hF : (homogeneousFrame 𝒜 (f^n) (homogeneousPower_degree 𝒜 hf n) V).val x =
      Localization.mk (f^n) 1 :=
    Proj.toTwistingSheaf_apply_apply (𝒜 := 𝒜) rfl V ⟨f^n,homogeneousPower_degree 𝒜 hf n⟩ x
  have hG : (homogeneousFrame 𝒜 (g^n) (homogeneousPower_degree 𝒜 hg n) V).val x =
      Localization.mk (g^n) 1 :=
    Proj.toTwistingSheaf_apply_apply (𝒜 := 𝒜) rfl V ⟨g^n,homogeneousPower_degree 𝒜 hg n⟩ x
  change _ = (c^n • homogeneousFrame 𝒜 (f^n) (homogeneousPower_degree 𝒜 hf n) V).val x
  rw [Proj.twistingSheaf.smul_apply,hF,hG,hp,Localization.mk_pow,Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp [s,mul_comm]

end EPI.ProjHomogeneousSectionFrame

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

abbrev originalCobleSexticSourcePowerFrame (i : Fin 3) (d : ℕ)
    (V : (Proj (grade K)).Opens) : Γ(Proj.twistingSheaf (grade K) ((6*d : ℕ) : ℤ),V) :=
  homogeneousFrame (grade K) ((forms K i)^d) (homogeneousPower_degree (grade K) (forms_grade K i) d) V

theorem original_Coble_sextic_source_power_frame_transition (i j : Fin 3) (d : ℕ)
    (V : (Proj (grade K)).Opens) (hi : V ≤ Proj.basicOpen (grade K) (forms K i)) :
    originalCobleSexticSourcePowerFrame K j d V =
      (((Proj (grade K)).presheaf.map (homOfLE hi).op
        (Proj.awayToSection (grade K) (forms K i) (formRatio K i j)))^d) •
        originalCobleSexticSourcePowerFrame K i d V :=
  homogeneousPower_frame_transition (grade K) (forms_grade K i) (forms_grade K j) d V hi

end EPIPaperISexticProj.E0AlgebraicSpecialization
