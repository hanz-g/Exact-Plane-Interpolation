import Mathlib.CategoryTheory.Adjunction.Unique

open CategoryTheory

set_option autoImplicit false
universe uC uE vC vE

variable {C : Type uC} {E : Type uE} [Category.{vC} C] [Category.{vE} E]
  {F F' : C ⥤ E} {G G' : E ⥤ C}

namespace EPIPaperI.CriticalAdjunctionTransportedLeftMateUnit

/-- A left-adjoint mate followed by a specified arrow. Compute the right
transpose at the level of a category, before any scheme/module coercions. -/
theorem unit_map_left_mate_postcompose (A : F ⊣ G) (B : F' ⊣ G')
    (r : G' ≅ G) (x : C) (Z : E) (b : F'.obj x ⟶ Z) :
    A.unit.app x ≫ G.map ((A.leftAdjointUniq (B.ofNatIsoRight r)).hom.app x ≫ b) =
      B.unit.app x ≫ G'.map b ≫ r.hom.app Z := by
  let C₀ := B.ofNatIsoRight r
  let e := (A.leftAdjointUniq C₀).hom.app x
  calc
    _ = (A.unit.app x ≫ G.map e) ≫ G.map b := by rw [Functor.map_comp, Category.assoc]
    _ = C₀.unit.app x ≫ G.map b :=
      congrArg (fun h : x ⟶ G.obj (F'.obj x) => h ≫ G.map b)
        (Adjunction.unit_leftAdjointUniq_hom_app A C₀ x)
    _ = (B.unit.app x ≫ r.hom.app (F'.obj x)) ≫ G.map b := rfl
    _ = B.unit.app x ≫ (r.hom.app (F'.obj x) ≫ G.map b) := Category.assoc _ _ _
    _ = B.unit.app x ≫ (G'.map b ≫ r.hom.app Z) :=
      congrArg (fun a : G'.obj (F'.obj x) ⟶ G.obj Z => B.unit.app x ≫ a) (r.hom.naturality b).symm

end EPIPaperI.CriticalAdjunctionTransportedLeftMateUnit
