import EPIPaperIActualPowerSeriesProperTwoFibresFinite
import EPIPaperIActualPowerSeriesFiniteAlgebraResiduePointIso
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The two actual point fibres of a proper power series zero scheme imply the original whole scheme is the trait. This uses native affine pushout, generic coefficient injection and the finite residue algebra criterion. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K]

theorem actual_powerSeries_proper_two_fibre_iso
    {Z Z₀ Zη : Scheme.{u}} (f : Z ⟶ Spec (.of (PowerSeries K)))
    (a₀ : Z₀ ⟶ Z) (r₀ : Z₀ ⟶ Spec (.of K))
    (aη : Zη ⟶ Z) (rη : Zη ⟶ Spec (.of (FractionRing (PowerSeries K))))
    (H₀ : IsPullback a₀ r₀ f (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
    (Hη : IsPullback aη rη f (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (FractionRing (PowerSeries K))))))
    [IsProper f] [IsIso r₀] [IsIso rη] : IsIso f := by
  have : IsFinite f := actual_powerSeries_proper_two_fibre_finite f a₀ r₀ aη rη H₀ Hη
  have : IsAffine Z := isAffine_of_isAffineHom f
  let R := PowerSeries K
  let F := FractionRing R
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
  let k := Spec.map (CommRingCat.ofHom (algebraMap R F))
  let φ := (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop
  have : IsIso r₀.appTop := Scheme.Γ.map_isIso r₀.op
  let e₀ := (asIso r₀.appTop).symm ≪≫ Scheme.ΓSpecIso (.of K)
  let ψ := a₀.appTop ≫ e₀.hom
  have hf : f.appTop ≫ (Iso.refl Γ(Z,⊤)).hom = (Scheme.ΓSpecIso (.of R)).hom ≫ φ := by
    change f.appTop ≫ 𝟙 _ = (Scheme.ΓSpecIso (.of R)).hom ≫ (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop
    rw [Category.comp_id,Iso.hom_inv_id_assoc]
  have hc : c.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom =
      (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)) :=
    Scheme.ΓSpecIso_naturality _
  have hr : r₀.appTop ≫ e₀.hom = (Scheme.ΓSpecIso (.of K)).hom ≫ 𝟙 _ := by
    change r₀.appTop ≫ inv r₀.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom =
      (Scheme.ΓSpecIso (.of K)).hom ≫ 𝟙 _
    rw [IsIso.hom_inv_id_assoc,Category.comp_id]
  have ha : a₀.appTop ≫ e₀.hom = (Iso.refl Γ(Z,⊤)).hom ≫ ψ :=
    (Category.id_comp _).symm
  have Hp : IsPushout (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))) φ (𝟙 _) ψ :=
    (isPushout_appTop_of_isPullback H₀).flip.of_iso
      (Scheme.ΓSpecIso (.of R)) (Scheme.ΓSpecIso (.of K)) (Iso.refl Γ(Z,⊤)) e₀ hc hf hr ha
  have hfin : φ.hom.Finite :=
    (f.finite_appTop).comp (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2)
  let q := inv rη ≫ aη
  have hq : q ≫ f = k := by
    change (inv rη ≫ aη) ≫ f = k
    rw [Category.assoc,Hη.w,← Category.assoc,IsIso.inv_hom_id,Category.id_comp]
  have hφ : φ ≫ q.appTop ≫ (Scheme.ΓSpecIso (.of F)).hom = CommRingCat.ofHom (algebraMap R F) := by
    change ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) ≫ q.appTop ≫
      (Scheme.ΓSpecIso (.of F)).hom = _
    rw [Category.assoc,← Scheme.Hom.comp_appTop_assoc,hq,Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  have hi : Function.Injective φ := by
    intro a b hab
    apply IsFractionRing.injective R F
    have h := ConcreteCategory.congr_hom hφ a
    have h' := ConcreteCategory.congr_hom hφ b
    exact h.symm.trans ((congrArg (fun z : Γ(Z,⊤) =>
      (Scheme.ΓSpecIso (.of F)).hom (q.appTop z)) hab).trans h')
  have : IsIso φ := actual_powerSeries_finite_algebra_residue_point_iso φ ψ Hp hfin hi
  have : IsIso f.appTop := IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of R)).inv _
  have hI : IsIso (Z.isoSpec.hom ≫ Spec.map f.appTop) := inferInstance
  have : IsIso (f ≫ (Spec (.of R)).isoSpec.hom) :=
    (Scheme.isoSpec_hom_naturality f) ▸ hI
  exact IsIso.of_isIso_comp_right f (Spec (.of R)).isoSpec.hom

end
end EPI.Incidence.Coble.ActualSecondGeometry
