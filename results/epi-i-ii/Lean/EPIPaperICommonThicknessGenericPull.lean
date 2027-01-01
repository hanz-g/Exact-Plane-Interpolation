import EPIPaperICommonThicknessLeadingOrders

/-! I, §7.1. Compatible germs along a component of a contracted fibre. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. Stalk pullbacks in a contracted fibre, with specialization along a component. -/
variable {x z : X} {y : Y} {c : X ⟶ Y} {j : E ⟶ X} {p : E}

/-- The stalk map written at a specified target point. -/
def fromPoint (c : X ⟶ Y) (x : X) (h : c x = y) :
    Y.presheaf.stalk y →+* X.presheaf.stalk x :=
  (Y.presheaf.stalkSpecializes (specializes_of_eq h) ≫ c.stalkMap x).hom

theorem at_self (c : X ⟶ Y) (x : X) : fromPoint c x rfl = (c.stalkMap x).hom := by
  unfold fromPoint
  rw [TopCat.Presheaf.stalkSpecializes_refl,Category.id_comp]

theorem at_local (h : c x = y) : IsLocalHom (fromPoint c x h) := by
  subst y
  rw [at_self]
  infer_instance

theorem at_comp (h : j p = x) (l : c x = y) (a : Y.presheaf.stalk y) :
    fromPoint j p h (fromPoint c x l a) = fromPoint (j ≫ c) p ((congrArg c h).trans l) a := by
  subst x y
  rw [at_self,at_self]
  refine Eq.trans ?_ (DFunLike.congr_fun (at_self (j ≫ c) p) a).symm
  exact (congrArg (fun f => CommRingCat.Hom.hom f a) (j.stalkMap_comp c p)).symm

theorem at_specializes (s : z ⤳ x) (v : c z = y) (w : c x = y)
    (a : Y.presheaf.stalk y) :
    X.presheaf.stalkSpecializes s (fromPoint c x w a) = fromPoint c z v a := by
  unfold fromPoint
  change X.presheaf.stalkSpecializes s ((_ ≫ c.stalkMap x) a) = _
  rw [← ConcreteCategory.comp_apply,Category.assoc,← c.stalkSpecializes_stalkMap,
    ← Category.assoc,TopCat.Presheaf.stalkSpecializes_comp]
end

section
/-! I, §7.1. A pullback at a closed point specializes to the same element at the generic point. -/
open TopologicalSpace
variable [AlgebraicGeometry.IsIntegral E]
variable {x : X} {y : Y} {c : X ⟶ Y} {j : E ⟶ X} {p : E}

def toward (j : E ⟶ X) (p : E) (h : j p = x) :
    X.presheaf.stalk x →+* X.presheaf.stalk (j (genericPoint E)) :=
  (X.presheaf.stalkSpecializes (show j (genericPoint E) ⤳ x from h ▸
    (show genericPoint E ⤳ p from (genericPoint_spec E).specializes trivial).map j.continuous)).hom

abbrev residue (j : E ⟶ X) :
    X.presheaf.stalk (j (genericPoint E)) →+* E.functionField :=
  (j.stalkMap (genericPoint E)).hom

theorem toward_residue (h : j p = x) (a : X.presheaf.stalk x) :
    residue j (toward j p h a) =
      algebraMap (E.presheaf.stalk p) E.functionField (fromPoint j p h a) := by
  subst x
  rw [at_self]
  have e := j.stalkSpecializes_stalkMap (genericPoint E) p
    ((genericPoint_spec E).specializes trivial)
  exact congrArg (fun f => CommRingCat.Hom.hom f a) e

theorem toward_point (h : j p = x) (l : c x = y)
    (r : c (j (genericPoint E)) = y) (a : Y.presheaf.stalk y) :
    toward j p h (fromPoint c x l a) = fromPoint c _ r a :=
  at_specializes _ r l a
end

end
end EPI.FastChain.Thickness
