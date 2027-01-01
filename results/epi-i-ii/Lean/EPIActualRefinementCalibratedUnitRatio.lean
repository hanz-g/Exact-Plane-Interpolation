import EPIActualRefinementCoefficientCommonOpenPullback
import EPIActualRefinementCoefficientAffineCommonOpen

/-! If actual canonical coefficient on a real common open is the
actual raw coefficient times a physical unit k, the raw coefficient
on the SAME actual affine refinement is k⁻¹ times the same polynomial.
The unit's field value is the inverse of the actual physical read,
not an independent branchwise scalar choice. -/
noncomputable section
namespace EPI.ActualAffineRefinementCoefficientNaturality
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_refined_common_open_calibrated_unit_ratio
    {X Y : Scheme.{u}} {A L K : Type u} [CommRing A] [CommRing L] [Field K]
    (f : X ⟶ Y) (U R : Y.Opens) (hR : R≤U)
    (P V : X.Opens) (hP : V≤P) (hV : V≤f⁻¹ᵁ U)
    (gR : Spec (CommRingCat.of L) ⟶ R.toScheme)
    (gV : Spec (CommRingCat.of L) ⟶ V.toScheme)
    (hCommon : gR≫R.ι=(gV≫V.ι)≫f)
    (e : P.toScheme ≅ Spec (CommRingCat.of A)) (ρ : A →+* L)
    (hAffine : gV≫V.ι=(Spec.map (CommRingCat.ofHom ρ)≫e.inv)≫P.ι)
    (a : Γ(Y,U)) (b : Γ(X,P)) (k : Γ(X,V)) (hk : IsUnit k)
    (hCoeff : X.presheaf.map (homOfLE hP).op b=f.appLE U V hV a*k)
    (ε : L →+* K) :
    ∃ u : Lˣ, actualRefinementCoefficient R gR (Y.presheaf.map (homOfLE hR).op a) =
      (↑u : L)*ρ (actualRefinementCoefficient P e.inv b) ∧
      ε (↑u : L)=(ε (actualRefinementCoefficient V gV k))⁻¹ := by
  let ψ := actualRefinementCoefficient V gV
  let φ := actualRefinementCoefficient R gR
  let gU := gR≫Y.homOfLE hR
  have hU : gU≫U.ι=(gV≫V.ι)≫f := by
    change (gR≫Y.homOfLE hR)≫U.ι=_
    exact (Category.assoc _ _ _).trans ((congrArg (gR≫·) (Scheme.homOfLE_ι _ _)).trans hCommon)
  have hRaw : φ (Y.presheaf.map (homOfLE hR).op a)=ψ (f.appLE U V hV a) :=
    (actual_refinement_coefficient_nested_open hR gR a).symm.trans
      (actual_refinement_coefficient_common_open_pullback f U V hV gU gV hU a)
  have hCan := actual_refinement_coefficient_affine_common_open P V hP e ρ gV hAffine b
  let hUnit := hk.map ψ
  let v : Lˣ := hUnit.unit
  have hVal : (↑v : L)=ψ k := hUnit.unit_spec
  have hMul : φ (Y.presheaf.map (homOfLE hR).op a)*(↑v : L)=
      ρ (actualRefinementCoefficient P e.inv b) :=
    (congrArg₂ (·*·) hRaw hVal).trans
      ((map_mul ψ (f.appLE U V hV a) k).symm.trans ((congrArg ψ hCoeff).symm.trans hCan))
  refine ⟨v⁻¹,?_ ,?_⟩
  · rw [← hMul,mul_comm (φ (Y.presheaf.map (homOfLE hR).op a)) (↑v : L),← mul_assoc,v.inv_mul,one_mul]
  · rw [←hVal]
    have hv0 : ε (↑v : L)≠0 := (IsUnit.map ε v.isUnit).ne_zero
    apply mul_right_cancel₀ hv0
    rw [← map_mul,v.inv_mul,map_one,inv_mul_cancel₀ hv0]
end EPI.ActualAffineRefinementCoefficientNaturality
