import BiranIINativeFlatReesCanonicalProjection
import BiranIINativeFlatPulledAffineChart

/-! Actual affine refinement of a genuine Cartesian Rees chart.
The new coefficient hom is extracted from the literal inclusion
of the smaller affine open; the new projection into the same
scheme is the canonical flat Rees scalar map followed by the
original chart arrow. No new center or new blowup is selected. -/
namespace BiranII.NativeReesAffineRefinement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open BiranII.NativeFlatReesCanonicalProjection
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_rees_affine_refinement
    {X Y : Scheme.{u}} (p : X ⟶ Y)
    (U V : Y.affineOpens) (hVU : V.val ≤ U.val)
    (J : Ideal Γ(Y,U.val)) (m : Proj (grade J) ⟶ X)
    (H : IsPullback (Proj.toSpecCoeff (grade J)) m U.property.fromSpec p) :
    ∃ (r : Γ(Y,U.val) ⟶ Γ(Y,V.val)),
      r.hom.Flat ∧
      Spec.map r = (V.property.isoSpec.inv ≫ Y.homOfLE hVU) ≫ U.property.isoSpec.hom ∧
      ∃ a : Proj (grade (J.map r.hom)) ⟶ Proj (grade J),
        IsPullback a (Proj.toSpecCoeff (grade (J.map r.hom))) (Proj.toSpecCoeff (grade J)) (Spec.map r) ∧
        IsPullback (Proj.toSpecCoeff (grade (J.map r.hom))) (a ≫ m) V.property.fromSpec p := by
  let j : V.val.toScheme ⟶ U.val.toScheme := Y.homOfLE hVU
  let d : Spec Γ(Y,V.val) ⟶ Spec Γ(Y,U.val) :=
    (V.property.isoSpec.inv ≫ j) ≫ U.property.isoSpec.hom
  let r : Γ(Y,U.val) ⟶ Γ(Y,V.val) := Spec.preimage d
  have hd : Spec.map r = d := Spec.map_preimage d
  have hdFlat : Flat d :=
    inferInstanceAs (Flat ((V.property.isoSpec.inv ≫ j) ≫ U.property.isoSpec.hom))
  have hr : r.hom.Flat := Flat.SpecMap_iff.mp (hd.symm ▸ hdFlat)
  have hU : U.property.isoSpec.hom ≫ U.property.fromSpec = U.val.ι := by
    rw [← U.property.isoSpec_inv_ι,← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  have hJ : j ≫ U.val.ι = V.val.ι := Scheme.homOfLE_ι Y hVU
  have hdu : d ≫ U.property.fromSpec = V.property.fromSpec := by
    change ((V.property.isoSpec.inv ≫ j) ≫ U.property.isoSpec.hom) ≫ U.property.fromSpec = _
    rw [Category.assoc,hU,Category.assoc,hJ,V.property.isoSpec_inv_ι]
  have hru : Spec.map r ≫ U.property.fromSpec = V.property.fromSpec :=
    (congrArg (· ≫ U.property.fromSpec) hd).trans hdu
  let _ : Algebra Γ(Y,U.val) Γ(Y,V.val) := r.hom.toAlgebra
  let _ : Module.Flat Γ(Y,U.val) Γ(Y,V.val) := hr
  let a : Proj (grade (J.map r.hom)) ⟶ Proj (grade J) :=
    Proj.map (nativeFlatReesScalarGradedMap (S := Γ(Y,V.val)) J)
      (nativeFlatReesScalarGradedIrrelevant (S := Γ(Y,V.val)) J)
  have HA : IsPullback a (Proj.toSpecCoeff (grade (J.map r.hom)))
      (Proj.toSpecCoeff (grade J)) (Spec.map r) :=
    actual_native_flat_rees_canonical_projection_cartesian (S := Γ(Y,V.val)) J
  have HS := (HA.paste_horiz H.flip).flip
  rw [hru] at HS
  exact ⟨r,hr,hd,a,HA,HS⟩

end
end BiranII.NativeReesAffineRefinement
