import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import Mathlib.LinearAlgebra.Span.Defs

/-! The canonical local section product J·M, as a submodule of the
very same M. It is not a claim about any separately named Cartier map. -/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.SchemeActualIdealTimesModule

universe u
noncomputable section
variable {Y : Scheme.{u}} (J : Y.IdealSheafData) (M : Y.Modules)

def productGenerators (U : Y.Opens) : Set Γ(M, U) :=
  {s | ∃ a ∈ J.sections U, ∃ t : Γ(M, U), a • t = s}

/-- This is an actual subpresheaf: the ideal coefficient and its module
section both restrict in the same structure sheaf. -/
def sectionProductPresheaf : M.val.Submodule where
  obj U := Submodule.span Γ(Y, U.unop) (productGenerators J M U.unop)
  map {U V} f := by
    apply Submodule.span_le.mpr
    intro s hs
    obtain ⟨a, ha, t, rfl⟩ := hs
    change M.presheaf.map f.unop.op (a • t) ∈
      Submodule.span Γ(Y, V.unop) (productGenerators J M V.unop)
    rw [M.map_smul f.unop]
    exact Submodule.subset_span ⟨(Y.presheaf.map f.unop.op).hom a,
      J.map_mem_sections f.unop ha, M.presheaf.map f.unop.op t, rfl⟩

/-- Sheafify the section product *within the original ambient module*. -/
def idealTimesModule : M.Submodule :=
  (sectionProductPresheaf J M).sheafify

abbrev inclusion : (idealTimesModule J M).toSheafOfModules ⟶ M :=
  (idealTimesModule J M).ι

theorem inclusion_app_injective (U : Y.Opens) :
    Function.Injective (Scheme.Modules.Hom.app (X := Y) (inclusion J M) U) :=
  Subtype.val_injective

/-- Actual pointwise products are read back through the actual inclusion. -/
theorem lift_product (U : Y.Opens) (a : Γ(Y, U)) (ha : a ∈ J.sections U) (t : Γ(M, U)) :
    ∃ s : Γ((idealTimesModule J M).toSheafOfModules, U), Scheme.Modules.Hom.app (X := Y) (inclusion J M) U s = a • t := by
  have hs₀ : a • t ∈ (sectionProductPresheaf J M).obj (op U) :=
    Submodule.subset_span ⟨a, ha, t, rfl⟩
  have hs : a • t ∈ (idealTimesModule J M).toSubmodule.obj (op U) :=
    (sectionProductPresheaf J M).le_sheafify (op U) hs₀
  exact ⟨⟨a • t, hs⟩, rfl⟩

/-- On the actual support complement the coefficient one lies in J, so
every ambient section lifts, without a frame or a restriction epi. -/
theorem inclusion_app_offSupport_bijective (U : Y.Opens) (hU : U ≤ J.support.compl) :
    Function.Bijective (Scheme.Modules.Hom.app (X := Y) (inclusion J M) U) := by
  refine ⟨inclusion_app_injective J M U, ?_⟩
  intro t
  have hOne := (J.one_mem_sections_iff_le_support_compl U).mpr hU
  obtain ⟨s, hs⟩ := lift_product J M U 1 hOne t
  exact ⟨s, hs.trans (one_smul Γ(Y, U) t)⟩

end
end EPI.SchemeActualIdealTimesModule
