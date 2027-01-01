import BiranIINativeProjectiveHyperplaneMultiplyFlexible
import BiranIIProjectiveLabelledHyperplaneIdeal
import BiranIIProjectiveCoordinateChartBasisFlexible

namespace BiranII.NativeProjectiveHyperplaneAffineCoeffFlexible
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open BiranII.NativeProjectiveHyperplaneMultiplyFlexible BiranII.ProjectiveCoordinateChartBasisFlexible
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v
variable {σ : Type v} {k : Type (max u v)} [Field k]
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "P" => (Proj G)
local notation "B" b:arg => (Away G (MvPolynomial.X b))

abbrev nativeHyperplaneChart (b : σ) : Spec (CommRingCat.of (B b)) ⟶ P :=
  Proj.awayι G (MvPolynomial.X b) (MvPolynomial.X_mem_homogeneousSubmodule b) Nat.one_pos

abbrev nativeHyperplaneAffine (b : σ) : (Proj G).affineOpens :=
  ⟨nativeHyperplaneChart (k := k) b ''ᵁ ⊤,
    (isAffineOpen_top _).image_of_isOpenImmersion (nativeHyperplaneChart (k := k) b)⟩

theorem actual_native_hyperplane_affine_eq (b : σ) :
    (nativeHyperplaneAffine (k := k) b).val = Proj.basicOpen G (MvPolynomial.X b) :=
  (nativeHyperplaneChart (k := k) b).image_top_eq_opensRange.trans
    (Proj.opensRange_awayι G (MvPolynomial.X b) (MvPolynomial.X_mem_homogeneousSubmodule b) Nat.one_pos)

def nativeHyperplaneAffineCoeff (a b : σ) : Γ(P, (nativeHyperplaneAffine (k := k) b).val) :=
  (Proj G).presheaf.map (homOfLE (actual_native_hyperplane_affine_eq (k := k) b).le).op
    (nativeProjectiveHyperplaneCoeff (k := k) a b)

theorem actual_native_hyperplane_affine_coeff_appIso (a b : σ) :
    ((nativeHyperplaneChart (k := k) b).appIso ⊤).hom
      (nativeHyperplaneAffineCoeff (k := k) a b) =
      (Scheme.ΓSpecIso (CommRingCat.of (B b))).inv (TauCeti.MvPolynomial.awayXRatio (R := k) b a) := by
  let j := nativeHyperplaneChart (k := k) b
  let U := Proj.basicOpen G (MvPolynomial.X b)
  let V := (nativeHyperplaneAffine (k := k) b).val
  let v : V ⟶ U := homOfLE (actual_native_hyperplane_affine_eq (k := k) b).le
  let r := TauCeti.MvPolynomial.awayXRatio (R := k) b a
  let hTop : ⊤ ≤ j ⁻¹ᵁ U := Proj.top_le_awayι_preimage_basicOpen
    (MvPolynomial.X_mem_homogeneousSubmodule b) Nat.one_pos
  have h : (Proj G).presheaf.map v.op ≫ (j.appIso ⊤).hom = j.appLE U ⊤ hTop := by
    rw [Scheme.Hom.appIso_hom',Scheme.Hom.map_appLE]
  change (j.appIso ⊤).hom ((Proj G).presheaf.map v.op (Proj.awayToSection G (MvPolynomial.X b) r)) = _
  rw [← CommRingCat.comp_apply,h,← CommRingCat.comp_apply,Proj.awayToSection_comp_awayι_appLE]

private theorem regular_along_iso {A C : Type u} [CommRing A] [CommRing C]
    (e : A ≃+* C) (r : A) (h : IsSMulRegular A r) : IsSMulRegular C (e r) := by
  intro x y hxy
  apply e.symm.injective
  apply h
  change r * e.symm x = r * e.symm y
  change e r * x = e r * y at hxy
  simpa only [map_mul, RingEquiv.symm_apply_apply] using congrArg e.symm hxy

theorem actual_native_hyperplane_ratio_regular (a b : σ) :
    IsSMulRegular (B b) (TauCeti.MvPolynomial.awayXRatio (R := k) b a) := by
  classical
  by_cases h : a = b
  · subst a
    rw [TauCeti.MvPolynomial.awayXRatio_self]
    intro x y he
    simpa only [one_smul] using he
  · let e := projectiveCoordinateChartBasis (k := k) b
    let t : {i : σ // i ≠ b} := ⟨a,h⟩
    have hE : e (MvPolynomial.X t) = TauCeti.MvPolynomial.awayXRatio (R := k) b a :=
      actual_projective_coordinate_chart_basis_variable b t
    rw [← hE]
    exact regular_along_iso e.toRingEquiv (MvPolynomial.X t) (MvPolynomial.isRegular_X (n := t) (R := k)).left

theorem actual_native_hyperplane_affine_coeff_regular (a b : σ) :
    IsSMulRegular Γ(P,(nativeHyperplaneAffine (k := k) b).val)
      (nativeHyperplaneAffineCoeff (k := k) a b) := by
  let j := nativeHyperplaneChart (k := k) b
  let r := TauCeti.MvPolynomial.awayXRatio (R := k) b a
  let c := nativeHyperplaneAffineCoeff (k := k) a b
  let e := (j.appIso ⊤).commRingCatIsoToRingEquiv.trans
    (Scheme.ΓSpecIso (CommRingCat.of (B b))).commRingCatIsoToRingEquiv
  have h : e c = r := by
    change (Scheme.ΓSpecIso (CommRingCat.of (B b))).hom ((j.appIso ⊤).hom c) = r
    rw [actual_native_hyperplane_affine_coeff_appIso, Iso.inv_hom_id_apply]
  have h' : e.symm r = c := (congrArg e.symm h).symm.trans (e.symm_apply_apply c)
  change IsSMulRegular Γ(P,(nativeHyperplaneAffine (k := k) b).val) c
  rw [← h']
  exact regular_along_iso e.symm r (actual_native_hyperplane_ratio_regular (k := k) a b)
end
end BiranII.NativeProjectiveHyperplaneAffineCoeffFlexible
