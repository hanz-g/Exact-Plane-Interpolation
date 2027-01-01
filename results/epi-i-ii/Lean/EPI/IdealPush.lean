import EPI.StructurePush
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The ideal pushforward agrees with the pushforward as a sheaf of
modules if the structure comparison is an isomorphism. We retain the
actual image of a section under the comparison at each open. -/
namespace EPI.StructurePush
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]

theorem mem_kernel (U : Y.Opens) (s : Γ(Y, U)) :
    s ∈ f.ker.sections U ↔ (f.app U).hom s = 0 := by
  constructor
  · intro h
    have e : f.imageι.app U s = 0 := (f.ker.mem_sections_iff).mp h
    have q : ((f.toImage ≫ f.imageι).app U).hom s = 0 := by
      rw [Scheme.Hom.comp_app]
      change f.toImage.app _ (f.imageι.app U s) = 0
      rw [e,map_zero]
    exact (congrArg (fun g : X ⟶ Y => (g.app U).hom s = 0) f.toImage_imageι).mp q
  · intro h
    apply Scheme.IdealSheafData.mem_sections_of_forall_affineOpens
    intro V i
    rw [Scheme.Hom.ker_apply,RingHom.mem_ker]
    have hn := ConcreteCategory.congr_hom (f.naturality i.op) s
    exact hn.trans ((congrArg
      (X.presheaf.map ((Opens.map f.base).map i).op) h).trans (map_zero _))

variable (F : X.IdealSheafData)

theorem mem_map (U : Y.Opens) (s : Γ(Y, U)) :
    s ∈ (F.map f).sections U ↔ (f.app U).hom s ∈ F.sections (f ⁻¹ᵁ U) := by
  rw [Scheme.IdealSheafData.map,mem_kernel,Scheme.Hom.comp_app,F.mem_sections_iff]
  rfl

theorem unique_lift [IsIso (comparison f)] (U : Y.Opens) (s : Γ(X, f ⁻¹ᵁ U)) :
    s ∈ F.sections (f ⁻¹ᵁ U) ↔
      ∃! t : Γ(Y, U), t ∈ (F.map f).sections U ∧ (f.app U).hom t = s := by
  have := on_all f U
  have hb : Function.Bijective (f.app U).hom := ConcreteCategory.bijective_of_isIso _
  obtain ⟨t,rfl⟩ := hb.2 s
  rw [← mem_map]
  exact ⟨fun h => ⟨t,⟨h,rfl⟩,fun _ h' => hb.1 h'.2⟩,
    fun ⟨_,h,_⟩ => (hb.1 h.2) ▸ h.1⟩

def app (U : Y.Opens) :
    Γ((F.map f).sheaf, U) →ₗ[Γ(Y, U)] Γ((Scheme.Modules.pushforward f).obj F.sheaf, U) where
  toFun s := F.sectionMk ((f.app U).hom (Scheme.Modules.Hom.app (F.map f).sheafι U s))
    ((mem_map f F U _).mp ((F.map f).sheafι_app_mem _ s))
  map_add' s t := by
    apply F.sheafι_app_injective (f ⁻¹ᵁ U)
    exact map_add (f.app U).hom (Scheme.Modules.Hom.app (F.map f).sheafι U s)
      (Scheme.Modules.Hom.app (F.map f).sheafι U t)
  map_smul' c s := by
    apply F.sheafι_app_injective (f ⁻¹ᵁ U)
    exact map_mul (f.app U).hom c (Scheme.Modules.Hom.app (F.map f).sheafι U s)

def idealComparison : (F.map f).sheaf ⟶ (Scheme.Modules.pushforward f).obj F.sheaf :=
  ⟨{ app := fun U => by
       let h := ModuleCat.ofHom (app f F U.unop)
       exact h
     naturality := by
       intro U V i
       ext s
       apply F.sheafι_app_injective (f ⁻¹ᵁ V.unop)
       exact ConcreteCategory.congr_hom (f.naturality i)
         (Scheme.Modules.Hom.app (F.map f).sheafι U.unop s) }⟩

theorem idealComparison_apply (U : Y.Opens) (s : Γ((F.map f).sheaf, U)) :
    Scheme.Modules.Hom.app F.sheafι (f ⁻¹ᵁ U)
        (Scheme.Modules.Hom.app (idealComparison f F) U s) =
      (f.app U).hom (Scheme.Modules.Hom.app (F.map f).sheafι U s) := rfl

theorem idealComparison_iso [IsIso (comparison f)] : IsIso (idealComparison f F) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have := on_all f U
  have hb : Function.Bijective (f.app U).hom := ConcreteCategory.bijective_of_isIso _
  constructor
  · intro s t h
    apply (F.map f).sheafι_app_injective U
    apply hb.1
    exact congrArg (Scheme.Modules.Hom.app F.sheafι (f ⁻¹ᵁ U)) h
  · intro s
    obtain ⟨t,⟨ht,e⟩,_⟩ := (unique_lift f F U _).mp (F.sheafι_app_mem (f ⁻¹ᵁ U) s)
    exact ⟨(F.map f).sectionMk t ht,F.sheafι_app_injective _ e⟩

end
end EPI.StructurePush
