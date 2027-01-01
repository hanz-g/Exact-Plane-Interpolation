import EPISpecializedSurfaceEquation

/-! Scalar specialization commutes with pulling the same homogeneous section to the marked blowup. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPI.Incidence.Marked hiding X
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open ProjectiveMarks RadialChart BlowCenter BlowBase TwoWeights Bridge ReesChange
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {W : Ten → Fin 2 → R}
variable {n : ℕ}

variable (σ : R →+* S) (d : Separated W)

def scalar (X : Scheme.{u}) (π : X ⟶ Copies.SpecOf R) (a : R) : Γ(X,⊤) :=
  π.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)

theorem scalar_res {X Y : Scheme.{u}} (i : X ⟶ Y) (p : Y ⟶ Copies.SpecOf R)
    (q : X ⟶ Copies.SpecOf S) (e : i ≫ p = q ≫ PlaneBase.ofRing σ) (a : R) :
    i.appTop (scalar Y p a) = scalar X q (σ a) := by
  unfold scalar
  rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,e,Scheme.Hom.comp_appTop]
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ)).symm a
  exact congrArg (fun t => q.appTop t) h

abbrev pullTop {X Y : Scheme.{u}} (i : X ⟶ Y) (M : Y.Modules) (s : Γ(M,⊤)) :
    Γ((AlgebraicGeometry.Scheme.Modules.pullback i).obj M,⊤) :=
  i.pullbackSections M ⊤ s

theorem pullTop_smul {X Y : Scheme.{u}} (i : X ⟶ Y) (M : Y.Modules) (s : Γ(M,⊤))
    (a : Γ(Y,⊤)) :
    pullTop i M (a • s) = i.appTop a • pullTop i M s := by
  let L := i.pullbackSectionsLE M ⊤ ⊤ i.preimage_top.ge
  have e (t : Γ(M,⊤)) : pullTop i M t = L t := (i.pullbackSectionsLE_top M t).symm
  have j : i.appLE ⊤ ⊤ i.preimage_top.ge = i.appTop := i.appLE_eq_app
  rw [e,e,map_smulₛₗ]
  exact congrArg (fun l : Γ(Y,⊤) ⟶ Γ(X,⊤) => l.hom a • L s) j

theorem pull_scalar {X Y : Scheme.{u}} (i : X ⟶ Y) (p : Y ⟶ Copies.SpecOf R)
    (q : X ⟶ Copies.SpecOf S) (e : i ≫ p = q ≫ PlaneBase.ofRing σ) (a : R)
    (M : Y.Modules) (s : Γ(M,⊤)) :
    pullTop i M (scalar Y p a • s) = scalar X q (σ a) • pullTop i M s := by
  rw [pullTop_smul,scalar_res σ i p q e]

theorem raised_smul (W : Ten → Fin 2 → R) (a : R) (F : planeGrading R n) :
    raised W (a • F) = scalar _ (BlowCenter.family W) a • raised W F := by
  have h : originalAmbientFormsEquiv R n (a • F) =
      scalar _ (ProjectiveMarks.base R) a • originalAmbientFormsEquiv R n F :=
    (Proj.toSpecCoeff_appTop_smul_toTwistingSheaf (planeGrading R) rfl a F).symm
  change pullTop (down W) (Twist R (n : ℤ)) _ = _
  rw [h,pullTop_smul]
  have eq : (down W).appTop (scalar _ (ProjectiveMarks.base R) a) =
      scalar _ (BlowCenter.family W) a := by
    unfold scalar BlowCenter.family
    rw [Scheme.Hom.comp_appTop]
    rfl
  rw [eq]

theorem special_smul (a : R) (F : planeGrading R n) :
    pullTop (transfer σ d) (upstairs W n) (raised W (a • F)) =
    scalar _ (BlowCenter.family (PlaneBase.change σ W)) (σ a) •
      pullTop (transfer σ d) (upstairs W n) (raised W F) := by
  rw [raised_smul]
  exact pull_scalar σ _ _ _ (surface_square σ d).w a _ _

theorem special_multiple (a : R) (ha : σ a = 0) (F : planeGrading R n) :
    pullTop (transfer σ d) (upstairs W n) (raised W (a • F)) = 0 := by
  rw [special_smul,ha]
  have hz : scalar _ (BlowCenter.family (PlaneBase.change σ W)) (0 : S) = 0 := by
    unfold scalar
    exact (congrArg (fun c => (BlowCenter.family (PlaneBase.change σ W)).appTop c)
      (map_zero (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom)).trans (map_zero
        (BlowCenter.family (PlaneBase.change σ W)).appTop.hom)
  rw [hz,zero_smul]

end
end EPI.Incidence.Coble.Hartogs
