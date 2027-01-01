import EPIPaperICriticalProjectiveX0WeightFrame

/-! Native scalar transport of the actual original homogeneous section,
before choosing the proper projection. Specializing π to the true glued
map gives its original coefficient-ring action; no quotient or frame
surrogate is used. -/
namespace EPIPaperI.CriticalOriginalProjectiveNativeHomogeneousPullbackScalar
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R] {Y : Scheme.{u}}
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev originalNativeProjectivePullHomogeneous
    (π : Y ⟶ (Proj (planeGrading R))) {D : ℕ} (F : planeGrading R D) :
    Γ((Scheme.Modules.pullback π).obj (Proj.twistingSheaf (planeGrading R) (D : ℤ)), ⊤) :=
  let L := Proj.twistingSheaf (planeGrading R) (D : ℤ)
  let M := (Scheme.Modules.pullback π).obj L
  (M.presheaf.map (homOfLE (Scheme.Hom.preimage_top π).ge).op).hom
    ((((pullbackPushforwardAdjunction π).unit.app L).app ⊤).hom
      (Proj.toTwistingSheaf (planeGrading R) rfl ⊤ F))

abbrev originalNativeProjectiveTopCoefficient (π : Y ⟶ (Proj (planeGrading R))) :
    R →+* Γ(Y, ⊤) :=
  ((π.appLE ⊤ ⊤ (Scheme.Hom.preimage_top π).ge).hom).comp
    (((Proj.toSpecCoeff (planeGrading R)).appTop.hom).comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

theorem original_native_projective_pull_homogeneous_smul
    (π : Y ⟶ (Proj (planeGrading R))) {D : ℕ} (c : R) (F : planeGrading R D) :
    originalNativeProjectivePullHomogeneous π (c • F) =
      (originalNativeProjectiveTopCoefficient π c) • originalNativeProjectivePullHomogeneous π F := by
  let L := Proj.twistingSheaf (planeGrading R) (D : ℤ)
  let M := (Scheme.Modules.pullback π).obj L
  let U : (Proj (planeGrading R)).Opens := ⊤
  let V : Y.Opens := π ⁻¹ᵁ U
  let η : L ⟶ (Scheme.Modules.pushforward π).obj M := (pullbackPushforwardAdjunction π).unit.app L
  let e : Γ(L, U) ⟶ Γ(M, V) := η.app U
  let a : (⊤ : Y.Opens) ⟶ V := homOfLE (Scheme.Hom.preimage_top π).ge
  let ρ : Γ(M, V) ⟶ Γ(M, (⊤ : Y.Opens)) := M.presheaf.map a.op
  let s : Γ(L, U) := Proj.toTwistingSheaf (planeGrading R) rfl U F
  let c₀ : Γ((Proj (planeGrading R)), U) := (Proj.toSpecCoeff (planeGrading R)).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)
  let c₁ : Γ(Y, V) := (π.app U).hom c₀
  have hF : Proj.toTwistingSheaf (planeGrading R) (rfl : (D : ℤ) = D) U (c • F) =
      c₀ • s :=
    (Proj.toSpecCoeff_appTop_smul_toTwistingSheaf (planeGrading R) rfl c F).symm
  have hη : e.hom (c₀ • s) = c₁ • e.hom s :=
    Scheme.Modules.Hom.app_smul (U := U) η c₀ s
  have hr : ρ.hom (c₁ • e.hom s) = originalNativeProjectiveTopCoefficient π c • ρ.hom (e.hom s) :=
    M.map_smul a c₁ (e.hom s)
  exact (congrArg (fun t : Γ(L, U) => ρ.hom (e.hom t)) hF).trans ((congrArg ρ.hom hη).trans hr)

end
end EPIPaperI.CriticalOriginalProjectiveNativeHomogeneousPullbackScalar
