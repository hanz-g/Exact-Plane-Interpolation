import EPIPaperIIncidenceNullity

/-! Removing rows that are forced on the fibre product of two linear maps. -/
namespace EPI.Incidence.Coble.TwoWeights.Matching
noncomputable section
set_option autoImplicit false
open LinearMap Module
variable {K X Y Z F G : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
  [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
variable (t : X →ₗ[K] F × G) (p : Y →ₗ[K] F) (q : Z →ₗ[K] G)
  (U : Submodule K Y) (V : Submodule K Z)

abbrev solutions := ker (difference t ((p.domRestrict U).prodMap (q.domRestrict V)))

def forget : solutions t p q U V →ₗ[K] X × Y × Z :=
  ((LinearMap.id (R := K) (M := X)).prodMap (U.subtype.prodMap V.subtype)).domRestrict _

theorem forget_injective : Function.Injective (forget t p q U V) := by
  intro a b h
  have e := congrArg Prod.fst h
  have f := congrArg (fun s => s.2.1) h
  have g := congrArg (fun s => s.2.2) h
  exact Subtype.ext (Prod.ext e (Prod.ext (Subtype.ext f) (Subtype.ext g)))

theorem forget_iff (x : X) (y : Y) (z : Z) :
    (x,y,z) ∈ range (forget t p q U V) ↔ t x = (p y,q z) ∧ y ∈ U ∧ z ∈ V := by
  constructor
  · rintro ⟨⟨⟨a,⟨b,hb⟩,⟨c,hc⟩⟩,e⟩,w⟩
    change (a,b,c) = (x,y,z) at w
    obtain rfl : a = x := congrArg Prod.fst w
    obtain rfl : b = y := congrArg (fun s => s.2.1) w
    obtain rfl : c = z := congrArg (fun s => s.2.2) w
    exact ⟨sub_eq_zero.mp (mem_ker.mp e),hb,hc⟩
  · rintro ⟨e,u,v⟩
    exact ⟨⟨(x,⟨y,u⟩,⟨z,v⟩),mem_ker.mpr (sub_eq_zero.mpr e)⟩,rfl⟩

theorem remove_forced (U' : Submodule K Y) (V' : Submodule K Z)
    (h : ∀ x y z, t x = (p y,q z) → ((y ∈ U ∧ z ∈ V) ↔ (y ∈ U' ∧ z ∈ V'))) :
    finrank K (solutions t p q U V) = finrank K (solutions t p q U' V') := by
  have e : range (forget t p q U V) = range (forget t p q U' V') := by
    ext ⟨x,y,z⟩
    rw [forget_iff,forget_iff]
    exact and_congr_right (h x y z)
  rw [← finrank_range_of_inj (forget_injective t p q U V),
    ← finrank_range_of_inj (forget_injective t p q U' V'),e]

end
end EPI.Incidence.Coble.TwoWeights.Matching
