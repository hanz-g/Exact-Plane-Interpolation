import BiranIINativeMarkedThickeningOpen
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! For the actual F-valued closed mark on a selected affine open,
its literal residue coefficient is the actual appLE followed by
ΓSpecIso. The native thickened ideal and support are exactly those
of the corresponding ring kernel powers, including weight zero. -/
namespace BiranII.NativeSelectedAffineMarkCoefficient
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_selected_affine_mark_coefficient
    {F : Type u} [Field F] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of F))]
    (m : Spec (CommRingCat.of F) ⟶ Y) [IsClosedImmersion m]
    (hm : m ≫ (Y ↘ Spec (CommRingCat.of F)) = 𝟙 _)
    (U : Y.affineOpens)
    (hTop : (⊤ : (Spec (CommRingCat.of F)).Opens) ≤ m ⁻¹ᵁ U.val)
    (n : ℕ) :
    let B := Γ(Y,U.val)
    let _ : Algebra F B := ((Y.baseRingToStructurePresheaf F).app (op U.val)).hom.toAlgebra
    let r : B →+* F := (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom.comp (m.appLE U.val ⊤ hTop).hom
    ((m.ker^n).sections U.val = (RingHom.ker r)^n) ∧
      (((m.ker^n).support : Set Y) ⊆ (U.val : Set Y)) ∧
      ∀ c : F, r (algebraMap F B c) = c := by
  intro B algB r
  let _ : Algebra F B := algB
  let S := Spec (CommRingCat.of F)
  let σ := Scheme.ΓSpecIso (CommRingCat.of F)
  let j : (⊤ : S.Opens) ⟶ m ⁻¹ᵁ U.val := homOfLE hTop
  have hEq : (⊤ : S.Opens) = m ⁻¹ᵁ U.val := le_antisymm hTop le_top
  have hj : j = eqToHom hEq := Subsingleton.elim _ _
  let _ : IsIso j := by rw [hj]; infer_instance
  have hInj : Function.Injective (S.presheaf.map j.op).hom :=
    (ConcreteCategory.bijective_of_isIso (S.presheaf.map j.op)).1
  have hσ : Function.Injective σ.hom.hom :=
    (ConcreteCategory.bijective_of_isIso σ.hom).1
  have hK : m.ker.ideal U = RingHom.ker r := by
    rw [Scheme.Hom.ker_apply]
    ext z
    change (m.app U.val).hom z = 0 ↔ r z = 0
    change _ ↔ σ.hom.hom ((S.presheaf.map j.op).hom ((m.app U.val).hom z)) = 0
    constructor
    · intro hz
      rw [hz,map_zero,map_zero]
    · intro hz
      apply hInj
      apply hσ
      simpa only [map_zero] using hz
  have hIdeal : (m.ker^n).sections U.val = (RingHom.ker r)^n := by
    rw [(m.ker^n).sections_eq_ideal U, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, hK]
  have hSupp : ((m.ker^n).support : Set Y) ⊆ (U.val : Set Y) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Scheme.IdealSheafData.support_pow_succ,Scheme.Hom.support_ker,
        m.isClosedEmbedding.isClosed_range.closure_eq]
      rintro _ ⟨z,rfl⟩
      exact (Scheme.Hom.mem_preimage m).mp (hTop (Opens.mem_top z))
  refine ⟨hIdeal,hSupp,?_⟩
  intro c
  let _ : S.Over (Spec (CommRingCat.of F)) := ⟨𝟙 _⟩
  let _ : m.IsOver (Spec (CommRingCat.of F)) := ⟨hm⟩
  let _ : Algebra F Γ(S,⊤) := ((S.baseRingToStructurePresheaf F).app (op (⊤ : S.Opens))).hom.toAlgebra
  let _ : Algebra B Γ(S,⊤) := (m.appLE U.val ⊤ hTop).hom.toAlgebra
  let _ : IsScalarTower F B Γ(S,⊤) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE F m U.val ⊤ hTop
  have hSc : (m.appLE U.val ⊤ hTop).hom (algebraMap F B c) = algebraMap F Γ(S,⊤) c :=
    (IsScalarTower.algebraMap_apply F B Γ(S,⊤) c).symm
  change σ.hom.hom ((m.appLE U.val ⊤ hTop).hom (algebraMap F B c)) = c
  rw [hSc]
  change σ.hom.hom ((S.baseRingToStructurePresheaf F).app (op (⊤ : S.Opens)) c) = c
  rw [Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.ofHom_apply,
    Scheme.Modules.baseRingToGlobalSections_apply]
  change σ.hom.hom ((𝟙 S : S ⟶ S).appTop (σ.inv c)) = c
  rw [Scheme.Hom.id_appTop, ConcreteCategory.id_apply]
  exact σ.inv_hom_id_apply c
end
end BiranII.NativeSelectedAffineMarkCoefficient
