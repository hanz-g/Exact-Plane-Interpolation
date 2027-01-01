import EPI.IdealPush
import EPI.AffinePush

/-! A coefficient test over an affine base yields a canonical morphism of
module sheaves. It is an isomorphism on a qcqs source with the correct
coefficient ring. We retain the equality under the two inclusions. -/
namespace EPI.StructurePush
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite EPI.ChartExtension
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u

section
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (F : X.IdealSheafData)
  (G : Y.IdealSheafData) (he : F.map f = G)

def lift : G.sheaf ⟶ (Scheme.Modules.pushforward f).obj F.sheaf :=
  eqToHom (congrArg Scheme.IdealSheafData.sheaf he.symm) ≫ idealComparison f F

theorem lift_apply (U : Y.Opens) (s : Γ(G.sheaf, U)) :
    Scheme.Modules.Hom.app F.sheafι (f ⁻¹ᵁ U) (Scheme.Modules.Hom.app (lift f F G he) U s) =
      (f.app U).hom (Scheme.Modules.Hom.app G.sheafι U s) := by
  subst G
  exact idealComparison_apply f F U s

theorem lift_isIso [IsIso (comparison f)] : IsIso (lift f F G he) := by
  have := idealComparison_iso f F
  unfold lift
  infer_instance

theorem lift_iff (U : Y.Opens) (s : Γ(Y, U)) (he : F.map f = G) :
    s ∈ G.sections U ↔ (f.app U).hom s ∈ F.sections (f ⁻¹ᵁ U) := by
  subst G
  exact mem_map f F U s

theorem unique_lift_of_eq [IsIso (comparison f)] (U : Y.Opens) (s : Γ(X, f ⁻¹ᵁ U))
    (he : F.map f = G) :
    s ∈ F.sections (f ⁻¹ᵁ U) ↔
      ∃! t : Γ(Y, U), t ∈ G.sections U ∧ (f.app U).hom t = s := by
  subst G
  exact unique_lift f F U s

end

section
variable {X : Scheme.{u}} {A : Type u} [CommRing A] (f : X ⟶ Spec (.of A))
  (a : A →+* Γ(X, ⊤))
  (ha : a = f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)
  (hb : Function.Bijective a)

include ha hb in
theorem appTop_isIso : IsIso f.appTop := by
  have h : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom :=
    ConcreteCategory.bijective_of_isIso _
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  rw [ha] at hb
  exact (Function.Bijective.of_comp_iff _ h).mp hb

include ha hb in
theorem comparison_of_coeff [CompactSpace X] [QuasiSeparatedSpace X] :
    IsIso (comparison f) := by
  have := appTop_isIso f a ha hb
  exact affine_comparison f

end
end
end EPI.StructurePush
