import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Categorical exact scalar-extension comparison, formulated with the
literal ModuleCat.extendScalars rather than relying on a definally equal
instance of the tensor-product carrier. The map is the actual adjunction
transpose of I.toCotangent, retaining the original unit tensor. -/
noncomputable section
namespace EPI.ActualAffineQuotientIdealCotangentModule
open CategoryTheory TensorProduct
open scoped ChangeOfRings TensorProduct
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
private abbrev Q := R ⧸ I
private abbrev q := Ideal.Quotient.mk I
private abbrev M := ModuleCat.of R I
private abbrev C := ModuleCat.of (Q I) I.Cotangent
private abbrev E := (ModuleCat.extendScalars (q I)).obj (M I)
private abbrev uMap :=
  (ModuleCat.extendRestrictScalarsAdj (q I)).unit.app (M I)

private def cotangentToRestriction :
    M I ⟶ (ModuleCat.restrictScalars (q I)).obj (C I) :=
  ModuleCat.ofHom
    { toFun := I.toCotangent
      map_add' := I.toCotangent.map_add
      map_smul' := by
        intro r x
        change I.toCotangent (r • x) = (Ideal.Quotient.mk I r) • I.toCotangent x
        rw [show Ideal.Quotient.mk I r = algebraMap R (Q I) r from rfl,
          IsScalarTower.algebraMap_smul, map_smul] }

/-- The actual scalar-extension map to the native cotangent module. -/
def actual_extendScalars_ideal_toCotangent : E I ⟶ C I :=
  ((ModuleCat.extendRestrictScalarsAdj (q I)).homEquiv _ _).symm (cotangentToRestriction I)

theorem actual_extendScalars_ideal_toCotangent_unit (x : I) :
    actual_extendScalars_ideal_toCotangent I ((1 : Q I) ⊗ₜ[R,q I] x) = I.toCotangent x := by
  let e := (ModuleCat.extendRestrictScalarsAdj (q I)).homEquiv (M I) (C I)
  exact ConcreteCategory.congr_hom (e.apply_symm_apply (cotangentToRestriction I)) x

private theorem actual_every_tensor_is_unit_tensor (x : E I) :
    ∃ y : I, uMap I y = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨r • x, ?_⟩
    have h := (uMap I).hom.map_smul r x
    rw [ModuleCat.restrictScalars.smul_def] at h
    have h₂ := ModuleCat.ExtendScalars.smul_tmul (q I)
      (Ideal.Quotient.mk I r) (1 : Q I) (x : M I)
    rw [mul_one] at h₂
    exact h.trans h₂
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a+b, (map_add _ _ _).trans (congrArg₂ (·+·) ha hb)⟩

private theorem actual_tensor_unit_kills_ideal_smul :
    I • (⊤ : Submodule R I) ≤ LinearMap.ker (uMap I).hom := by
  refine Submodule.smul_le.mpr fun r hr x _ ↦ ?_
  rw [LinearMap.mem_ker, LinearMap.map_smul]
  rw [ModuleCat.restrictScalars.smul_def, Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_smul]
  rfl

private theorem actual_tensor_unit_eq_of_cotangent_eq (a b : I)
    (h : I.toCotangent a = I.toCotangent b) :
    uMap I a = uMap I b := by
  have hsub : a-b ∈ I • (⊤ : Submodule R I) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change I.toCotangent (a-b)=0
    rw [map_sub, h, sub_self]
  have hz := actual_tensor_unit_kills_ideal_smul I hsub
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hz
  exact hz

theorem actual_extendScalars_ideal_toCotangent_bijective :
    Function.Bijective (actual_extendScalars_ideal_toCotangent I) := by
  constructor
  · intro x y h
    obtain ⟨a, rfl⟩ := actual_every_tensor_is_unit_tensor I x
    obtain ⟨b, rfl⟩ := actual_every_tensor_is_unit_tensor I y
    change actual_extendScalars_ideal_toCotangent I ((1 : Q I) ⊗ₜ[R,q I] a) =
      actual_extendScalars_ideal_toCotangent I ((1 : Q I) ⊗ₜ[R,q I] b) at h
    rw [actual_extendScalars_ideal_toCotangent_unit,
      actual_extendScalars_ideal_toCotangent_unit] at h
    exact actual_tensor_unit_eq_of_cotangent_eq I a b h
  · intro y
    obtain ⟨b, hb⟩ := I.toCotangent_surjective y
    exact ⟨(1 : Q I) ⊗ₜ[R,q I] b, (actual_extendScalars_ideal_toCotangent_unit I b).trans hb⟩

/-- The actual ModuleCat scalar-extension isomorphism used by affine tilde. -/
def actualExtendScalarsIdealCotangentIso : E I ≅ C I :=
  (LinearEquiv.ofBijective (actual_extendScalars_ideal_toCotangent I).hom
    (actual_extendScalars_ideal_toCotangent_bijective I)).toModuleIso

theorem actualExtendScalarsIdealCotangentIso_hom_unit (x : I) :
    (actualExtendScalarsIdealCotangentIso I).hom ((1 : Q I) ⊗ₜ[R,q I] x) = I.toCotangent x :=
  actual_extendScalars_ideal_toCotangent_unit I x
end EPI.ActualAffineQuotientIdealCotangentModule
