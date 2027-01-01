import EPIActualSpecGlobalScalar

/-! Actual affine chart coordinates use the true map on global sections
and carry the original field coefficient to the chart algebra map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open EPI.ActualSpecGlobalScalar
open scoped AlgebraicGeometry

namespace EPI.ActualAffineChartGlobalCoordinates
universe u
variable {X : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]

abbrev affineChartGlobalCoordinates (e : X ≅ Spec (CommRingCat.of S)) :
    Γ(X,⊤) →+* S :=
  (e.inv.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom).hom

theorem affineChartGlobalCoordinates_injective (e : X ≅ Spec (CommRingCat.of S)) :
    Function.Injective (affineChartGlobalCoordinates e) := by
  let _ : IsIso e.inv.appTop := inferInstanceAs (IsIso (Scheme.Γ.map e.inv.op))
  exact (asIso (e.inv.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom)).commRingCatIsoToRingEquiv.injective

theorem affineChartGlobalCoordinates_comp_coefficient
    (e : X ≅ Spec (CommRingCat.of S)) (q : X ⟶ Spec (CommRingCat.of R)) (a : R →+* S)
    (hq : e.inv ≫ q = Spec.map (CommRingCat.ofHom a)) :
    (affineChartGlobalCoordinates e).comp (coefficient q) = a := by
  let b : CommRingCat.of R ⟶ CommRingCat.of S := CommRingCat.ofHom a
  let r := Scheme.ΓSpecIso (CommRingCat.of R)
  let s := Scheme.ΓSpecIso (CommRingCat.of S)
  have he : q.appTop ≫ e.inv.appTop = (Spec.map b).appTop :=
    (Scheme.Hom.comp_appTop e.inv q).symm.trans (congrArg Scheme.Hom.appTop hq)
  apply RingHom.ext
  intro z
  change s.hom (e.inv.appTop (q.appTop (r.inv z))) = a z
  have h₁ : e.inv.appTop (q.appTop (r.inv z)) = (Spec.map b).appTop (r.inv z) :=
    ConcreteCategory.congr_hom he (r.inv z)
  have h₂ : (Spec.map b).appTop (r.inv z) = s.inv (a z) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality b) z).symm
  exact (congrArg s.hom (h₁.trans h₂)).trans (s.inv_hom_id_apply (a z))

theorem coefficient_comp_scheme_map {Y : Scheme.{u}} (i : X ⟶ Y)
    (p : Y ⟶ Spec (CommRingCat.of R)) :
    i.appTop.hom.comp (coefficient p) = coefficient (i ≫ p) := by
  apply RingHom.ext
  intro r
  exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop i p).symm
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)

end EPI.ActualAffineChartGlobalCoordinates
