import TauCeti.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Modules.Sections

/-! Glue actual section preimages along two opens. Injectivity is needed
only on their genuine intersection, not on all subopens. -/
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.SchemeModuleSectionsTwoOpenDescent

universe u

theorem app_surjective_on_union
    {X : Scheme.{u}} {L M : X.Modules} (η : L ⟶ M) (U V : X.Opens)
    (hU : Function.Surjective (η.app U)) (hV : Function.Surjective (η.app V))
    (hUV : Function.Injective (η.app (U ⊓ V))) :
    Function.Surjective (η.app (U ⊔ V)) := by
  intro z
  let l : U ⟶ U ⊔ V := homOfLE le_sup_left
  let r : V ⟶ U ⊔ V := homOfLE le_sup_right
  let a : U ⊓ V ⟶ U := homOfLE inf_le_left
  let b : U ⊓ V ⟶ V := homOfLE inf_le_right
  let zU := M.presheaf.map l.op z
  let zV := M.presheaf.map r.op z
  obtain ⟨x, hx⟩ := hU zU
  obtain ⟨y, hy⟩ := hV zV
  have hTarget : M.presheaf.map a.op zU = M.presheaf.map b.op zV :=
    M.presheaf.map_map_apply_eq_map_map_apply l.op a.op r.op b.op z
  have hSource : L.presheaf.map a.op x = L.presheaf.map b.op y := by
    apply hUV
    exact (η.mapPresheaf.naturality_apply a.op x).trans
      ((congrArg (M.presheaf.map a.op) hx).trans
        (hTarget.trans ((congrArg (M.presheaf.map b.op) hy.symm).trans
          (η.mapPresheaf.naturality_apply b.op y).symm)))
  obtain ⟨s, hs, _⟩ :=
    TopCat.Presheaf.IsSheaf.existsUnique_gluing_sup L.isSheaf x y hSource
  obtain ⟨t, _, ht⟩ :=
    TopCat.Presheaf.IsSheaf.existsUnique_gluing_sup M.isSheaf zU zV hTarget
  have hImageU : M.presheaf.map l.op (η.app (U ⊔ V) s) = zU :=
    (η.mapPresheaf.naturality_apply l.op s).symm.trans
      ((congrArg (η.app U) hs.1).trans hx)
  have hImageV : M.presheaf.map r.op (η.app (U ⊔ V) s) = zV :=
    (η.mapPresheaf.naturality_apply r.op s).symm.trans
      ((congrArg (η.app V) hs.2).trans hy)
  refine ⟨s, ?_⟩
  exact (ht _ ⟨hImageU, hImageV⟩).trans (ht z ⟨rfl, rfl⟩).symm

end EPI.SchemeModuleSectionsTwoOpenDescent
