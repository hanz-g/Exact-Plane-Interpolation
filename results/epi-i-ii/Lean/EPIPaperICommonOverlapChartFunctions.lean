import EPIPaperICommonSpecializationRegularityFromNodes

/-! I, §§7–8. Restrictions of the sheaf of functions on one chart, multiplied by an overlap unit. Invertibility on the opposite chart. -/

namespace EPI.FastChain.Overlap
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U O W V : X.Opens} {ι : Type}

section
/-! Functions on a chart, as a sheaf on the ambient scheme. The scalar on every smaller intersection is the ordinary restriction. -/
abbrev slot (U W : X.Opens) := U.ι ''ᵁ (U.ι ⁻¹ᵁ W)

theorem slot_eq (U W : X.Opens) : slot U W = U ⊓ W := by
  rw [slot,Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι]

theorem in_open (U W : X.Opens) : slot U W ≤ U := by rw [slot_eq]; exact inf_le_left

theorem in_base (U W : X.Opens) : slot U W ≤ W := U.ι.image_preimage_le W

theorem slot_mono (h : O ≤ U) (k : V ≤ W) : slot O V ≤ slot U W := by
  rw [slot_eq,slot_eq]
  exact inf_le_inf h k

def res (h : O ≤ U) : Γ(X,U) →+* Γ(X,O) := (X.presheaf.map (homOfLE h).op).hom

theorem trans (h : O ≤ U) (k : W ≤ O) (r : Γ(X,U)) :
    res k (res h r) = res (k.trans h) r :=
  nested (unit X) r (homOfLE h) (homOfLE k) (homOfLE (k.trans h))

theorem res_self (r : Γ(X,U)) : res (le_refl U) r = r := by
  change X.presheaf.map (𝟙 (op U)) r = r
  rw [X.presheaf.map_id]
  rfl

theorem bijective_of_equal (h : O ≤ U) (e : O = U) : Function.Bijective (res h) := by
  subst O
  exact (show ⇑(res h) = id from funext (fun r => res_self r)) ▸ Function.bijective_id

abbrev chart (U : X.Opens) := (pushforward U.ι).obj ((unit X).restrict U.ι)

theorem chart_smul (r : Γ(X,W)) (s : Γ(X,slot U W)) :
    (r • (show (sectionsFunctor W).obj (chart U) from s) : (sectionsFunctor W).obj (chart U)) =
      (show (sectionsFunctor W).obj (chart U) from res (in_base U W) r * s) := by
  change (U.ι.appIso _).inv (U.ι.app W r) * s = _
  change (U.ι.appIso _).inv (U.ι.app W r) * s = res (in_base U W) r * s
  congr 1
  exact ConcreteCategory.congr_hom (U.ι.app_appIso_inv W) r
end

section
/-! Restriction between chart sheaves, multiplied by a function on the smaller open. -/
theorem scale_mul (h : O ≤ U) (f : Γ(X,O)) (r : Γ(X,W)) (s : Γ(X,slot U W)) :
    res (in_open O W) f * res (slot_mono h (le_refl W)) (res (in_base U W) r * s) =
    res (in_base O W) r * (res (in_open O W) f * res (slot_mono h (le_refl W)) s) := by
  rw [map_mul,trans,mul_left_comm]

def scale (h : O ≤ U) (f : Γ(X,O)) (W : X.Opens) :
    (sectionsFunctor W).obj (chart U) →ₗ[Γ(X,W)] (sectionsFunctor W).obj (chart O) where
  toFun s := res (in_open O W) f * res (slot_mono h (le_refl W)) s
  map_add' s t :=
    (congrArg (fun x => res (in_open O W) f * x)
      (map_add (res (slot_mono h (le_refl W))) s t)).trans (mul_add _ _ _)
  map_smul' r s := by
    rw [RingHom.id_apply,chart_smul (U:=O) r,chart_smul (U:=U) r s]
    exact scale_mul h f r s

def asHom {R : Type u} [CommRing R] {A B : ModuleCat.{u} R} (l : A →ₗ[R] B) : A ⟶ B :=
  ModuleCat.ofHom l

def edge (h : O ≤ U) (f : Γ(X,O)) : chart U ⟶ chart O where
  val :=
    { app := fun W => asHom (A:=(sectionsFunctor W.unop).obj (chart U))
        (B:=(sectionsFunctor W.unop).obj (chart O)) (scale h f W.unop)
      naturality := by
        intro W V g
        ext x
        change Γ(X,slot U W.unop) at x
        change res (in_open O V.unop) f * res (slot_mono h (le_refl V.unop))
          (res (slot_mono (le_refl U) g.unop.le) x) =
          res (slot_mono (le_refl O) g.unop.le)
            (res (in_open O W.unop) f * res (slot_mono h (le_refl W.unop)) x)
        rw [map_mul,trans,trans,trans] }

theorem edge_apply (h : O ≤ U) (f : Γ(X,O)) (s : Γ(X,slot U W)) :
    (edge h f).app W s = (show Γ(X,slot O W) from
      res (in_open O W) f * res (slot_mono h (le_refl W)) s) := rfl
end

section
/-! On one chart the restriction from the other chart to the overlap is invertible, including a unit transition. -/
theorem edge_bijective (h : O ≤ U) {f : Γ(X,O)} (u : IsUnit f) (e : slot O W = slot U W) :
    Function.Bijective ((sectionsFunctor W).map (edge h f)) := by
  have t : Function.Bijective (fun x : Γ(X,slot O W) => res (in_open O W) f * x) := by
    obtain ⟨c,e'⟩ := u.map (res (in_open O W))
    rw [← e']
    refine Function.bijective_iff_has_inverse.mpr ⟨fun x => (↑c⁻¹ : Γ(X,slot O W)) * x,?_,?_⟩
    · intro x
      exact c.inv_mul_cancel_left x
    · intro x
      exact c.mul_inv_cancel_left x
  exact t.comp (bijective_of_equal (slot_mono h (le_refl W)) e)

theorem first_bijective {f : Γ(X,U ⊓ O)} (u : IsUnit f) (w : W ≤ U) :
    Function.Bijective ((sectionsFunctor W).map (edge (inf_le_right : U ⊓ O ≤ O) f)) := by
  apply edge_bijective _ u
  rw [slot_eq,slot_eq,inf_assoc,inf_eq_right.mpr (inf_le_right.trans w)]

theorem second_bijective (w : W ≤ O) :
    Function.Bijective ((sectionsFunctor W).map (edge (inf_le_left : U ⊓ O ≤ U) 1)) := by
  apply edge_bijective _ isUnit_one
  rw [slot_eq,slot_eq,inf_assoc,inf_eq_right.mpr w]
end

end
end EPI.FastChain.Overlap
