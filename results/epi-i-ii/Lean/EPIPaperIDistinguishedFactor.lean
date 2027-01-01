import EPIPaperIGluedJetProfiles

/-! Insertion and removal of the distinguished factor are compatible
with every overlap equation, without a choice of local splitting
compatible on all overlaps. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]

theorem appendZero_injective {A : Type*} [CommRing A] {m : ℕ} :
    Function.Injective (appendZero (A:=A) (m:=m)) := by
  intro v w h
  funext i
  simpa only [appendZero,Fin.snoc_castSucc] using congrFun h i.castSucc

theorem appendZero_apply {A B : Type*} [CommRing A] [CommRing B] {m : ℕ}
    (f : A →+* B) (v : Fin m → A) : f ∘ appendZero v = appendZero (f ∘ v) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [appendZero]

namespace FlagAtlas
variable (C : FlagAtlas K) {m : ℕ}

theorem cross_append (e : C.edge) (v : Fin (m+1) → C.B e) :
    C.cross e (appendZero v) = appendZero (C.cross e v) := by
  funext i
  simp only [cross,shift_append]
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [appendZero,cross]

def insert (m : ℕ) : C.Family m →ₗ[K] C.Family (m+1) where
  toFun v i := appendZero (v i)
  map_add' u v := by
    funext i j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [appendZero]
  map_smul' r v := by
    funext i j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [appendZero]

theorem insert_inj : Function.Injective (C.insert m) := by
  intro u v h
  exact funext fun i => appendZero_injective (congrFun h i)

theorem insert_consistent (v : C.Family m) (e : C.edge) :
    C.consistent (C.insert m v) e ↔ C.consistent v e := by
  change (C.dst e).toRingHom ∘ appendZero (v (C.toChart e)) =
    C.cross e ((C.src e).toRingHom ∘ appendZero (v (C.fromChart e))) ↔ _
  rw [appendZero_apply,appendZero_apply,cross_append,appendZero_injective.eq_iff]
  rfl

theorem insert_mem (v : C.Family m) : C.insert m v ∈ C.space (m+1) ↔ v ∈ C.space m := by
  exact and_congr (forall_congr' (fun i => append_filtered (C.I i) (v i)))
    (forall_congr' (C.insert_consistent v))

def includeLower (m : ℕ) : C.space m →ₗ[K] C.space (m+1) :=
  ((C.insert m).comp (C.space m).subtype).codRestrict _ (fun v => (C.insert_mem v.val).mpr v.property)

theorem includeLower_injective (m : ℕ) : Function.Injective (C.includeLower m) :=
  fun v w h => Subtype.ext (C.insert_inj (show C.insert m v.val = C.insert m w.val from
    congrArg Subtype.val h))

end FlagAtlas
end
end EPI.Incidence.Coble.TwoWeights
