import TauCeti.AlgebraicGeometry.Scheme.Opens
import EPIActualAffineOpenSpecRingRead
import Mathlib.AlgebraicGeometry.AffineScheme
/-! The parameter of the specialized Taylor matrix is the actual
original affine point factor of the same mark on the selected fibre.
This is a literal appLE / ΓSpecIso equality along the two real arrows,
not an independent choice of a point in the coefficient ring. -/
namespace BiranII.NativeSelectedMarkGroundCoefficientComposition
open AlgebraicGeometry CategoryTheory
open EPI.ActualAffineOpenSpecRingRead
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_selected_mark_ground_affine_coefficient_composition
    {A F : Type u} [CommRing A] [Field F] {X Y : Scheme.{u}}
    (g : Y ⟶ X) (v : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion v]
    (U : X.Opens) (hU : v.opensRange = U)
    (hTopV : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ v ⁻¹ᵁ U)
    (m : Spec (CommRingCat.of F) ⟶ Y)
    (hTopM : (⊤ : (Spec (CommRingCat.of F)).Opens) ≤ m ⁻¹ᵁ (g ⁻¹ᵁ U))
    (q : A →+* F)
    (hMark : m ≫ g = Spec.map (CommRingCat.ofHom q) ≫ v) :
    let e := actualAffineOpenSpecRead v U hU hTopV
    let a : A →+* Γ(Y,g ⁻¹ᵁ U) := (g.app U).hom.comp e.symm.toRingHom
    let r : Γ(Y,g ⁻¹ᵁ U) →+* F :=
      (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom.comp (m.appLE (g ⁻¹ᵁ U) ⊤ hTopM).hom
    r.comp a = q := by
  intro e a r
  let u := Spec.map (CommRingCat.ofHom q)
  let σA := Scheme.ΓSpecIso (CommRingCat.of A)
  let σF := Scheme.ΓSpecIso (CommRingCat.of F)
  have ht : (⊤ : (Spec (CommRingCat.of F)).Opens) ≤ u ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens) := by simp
  have hTot : (⊤ : (Spec (CommRingCat.of F)).Opens) ≤ (m ≫ g) ⁻¹ᵁ U := hTopM
  have hUV : (⊤ : (Spec (CommRingCat.of F)).Opens) ≤ (u ≫ v) ⁻¹ᵁ U := by
    rw [show u ≫ v = m ≫ g from hMark.symm]
    exact hTot
  have hu : u.appLE ⊤ ⊤ ht = u.appTop := u.appLE_eq_app
  have hComp : g.app U ≫ m.appLE (g ⁻¹ᵁ U) ⊤ hTopM =
      v.appLE U ⊤ hTopV ≫ u.appTop := by
    calc
      _ = (m ≫ g).appLE U ⊤ hTot := (Scheme.Hom.comp_appLE m g U ⊤ hTot).symm
      _ = (u ≫ v).appLE U ⊤ hUV := Scheme.Hom.congr_appLE _ hMark U ⊤ hTot hUV
      _ = v.appLE U ⊤ hTopV ≫ u.appLE ⊤ ⊤ ht :=
        (Scheme.Hom.appLE_comp_appLE u v U ⊤ ⊤ hTopV ht).symm
      _ = _ := congrArg (v.appLE U ⊤ hTopV ≫ ·) hu
  have hRead (z : Γ(X,U)) : r ((g.app U).hom z) = q (e z) := by
    let b : Γ(Spec (CommRingCat.of A),⊤) := (v.appLE U ⊤ hTopV).hom z
    have hb : σA.inv (e z) = b :=
      σA.hom_inv_id_apply b
    have hNat : u.appTop (σA.inv (e z)) = σF.inv (q (e z)) :=
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom q)) (e z)).symm
    calc
      _ = σF.hom (u.appTop b) :=
        congrArg σF.hom (ConcreteCategory.congr_hom hComp z)
      _ = σF.hom (u.appTop (σA.inv (e z))) := congrArg (fun t => σF.hom (u.appTop t)) hb.symm
      _ = σF.hom (σF.inv (q (e z))) := congrArg σF.hom hNat
      _ = _ := σF.inv_hom_id_apply _
  ext z
  change r ((g.app U).hom (e.symm z)) = q z
  rw [hRead,e.apply_symm_apply]
end
end BiranII.NativeSelectedMarkGroundCoefficientComposition
