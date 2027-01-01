import EPIExtensionTwoLiftings

/-! Comparing the two fibre products over the first-order base.
Restriction kills the extra kernel at exactly the zero locus of the
section, provided the pulled back unit extension remains exact. -/
namespace EPI.ExtRow
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C]
  {A U : C} (D : ExtRow A A) (T : ExtRow U U) (b : U ⟶ A)
  (t : 𝟭 C ⟶ 𝟭 C) (hD : t.app D.E = D.p ≫ D.i) (hT : t.app T.E = T.p ≫ T.i)
  {B : Type u'} [Category.{v'} B] [Abelian B]
  (G : C ⥤ B) [G.Additive] [PreservesFiniteColimits G]
  (ht : ∀ V, G.map (t.app V) = 0)

include hD hT in
theorem first_order :
    t.app (pullback D.p (T.p ≫ b)) =
      pullback.snd D.p (T.p ≫ b) ≫ T.p ≫
        (b ≫ D.into (T.p ≫ b) + D.discarded T b) := by
  refine pullback.hom_ext ?_ ?_
  · refine (t.naturality (pullback.fst D.p (T.p ≫ b))).symm.trans ?_
    simp only [Functor.id_map,hD,Category.assoc,Preadditive.add_comp,
      into_fst,discard_fst,add_zero,pullback.condition_assoc]
  · refine (t.naturality (pullback.snd D.p (T.p ≫ b))).symm.trans ?_
    simp only [Functor.id_map,hT,Category.assoc,Preadditive.add_comp,
      into_snd,discard_p,comp_zero,zero_add]

include hT ht in
theorem iso_base : IsIso (G.map T.p) := by
  apply T.iso_quotient
  apply (cancel_epi (G.map T.p)).mp
  rw [← G.map_comp,← hT,ht,comp_zero]

include hD hT ht in
theorem discard_formula :
    G.map b ≫ G.map (D.into (T.p ≫ b)) + G.map (D.discarded T b) = 0 := by
  apply (cancel_epi (G.map (pullback.snd D.p (T.p ≫ b) ≫ T.p))).mp
  rw [← G.map_comp,← G.map_add,← G.map_comp,Category.assoc,
    ← D.first_order T b t hD hT,ht,comp_zero]

include hD hT ht in
theorem iso_forget (hb : G.map b = 0) : IsIso (G.map (D.forgetLift T b)) := by
  apply (D.forgotten T b).iso_quotient
  have h := D.discard_formula T b t hD hT G ht
  rwa [hb,zero_comp,zero_add] at h

include hD hT ht in
theorem iso_forget_iff (hm : Mono (G.map (D.into (T.p ≫ b)))) :
    IsIso (G.map (D.forgetLift T b)) ↔ G.map b = 0 := by
  refine ⟨fun e => ?_,D.iso_forget T b t hD hT G ht⟩
  have z : G.map (D.discarded T b) = 0 := by
    apply (cancel_mono (G.map (D.forgetLift T b))).mp
    rw [← G.map_comp,discard_forget,G.map_zero,zero_comp]
  have h := D.discard_formula T b t hD hT G ht
  rw [z,add_zero] at h
  exact (cancel_mono _).mp (h.trans zero_comp.symm)

end
end EPI.ExtRow
