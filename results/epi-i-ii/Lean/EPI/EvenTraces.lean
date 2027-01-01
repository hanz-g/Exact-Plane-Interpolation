import EPI.EvenRebase

/-! Omit only the even pencil condition. The resulting first possible
terms have canonical quotients by their individual fixed edge products. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap SplitPencil
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)

def free : Submodule K V where
  carrier := {x | C x = 0 ∧ ∀ i j, form K j (F i j x) ∈ (q i).loose j}
  zero_mem' := ⟨map_zero _,fun i j => by simp⟩
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,g⟩
    exact ⟨by rw [map_add,hx,hy,add_zero],fun i j => by
      rw [map_add,map_add];exact add_mem (h i j) (g i j)⟩
  smul_mem' := by
    rintro r x ⟨hx,h⟩
    exact ⟨by rw [map_smul,hx,smul_zero],fun i j => by
      rw [map_smul,map_smul];exact Submodule.smul_mem _ _ (h i j)⟩

theorem free_iff (x : V) :
    x ∈ free C q F ↔ C x = 0 ∧ ∀ i j, form K j (F i j x) ∈ (q i).loose j := Iff.rfl

def headMap (i : Even q) : free C q F →ₗ[K] R K :=
  (form K (q i.val).v.l).comp ((F i.val (q i.val).v.l).comp (free C q F).subtype)

theorem head_mem (i : Even q) (x : free C q F) :
    headMap C q F i x ∈ multiple (q i.val).fixed (forms K (2*price q i)) := by
  have l := ((free_iff C q F x.val).mp x.property).2 i.val (q i.val).v.l
  rw [loose,ite_eq_left ⟨i.property,rfl⟩] at l
  exact l

def evenForm (i : Even q) : free C q F →ₗ[K] forms K (2*price q i) :=
  (unmul (q i.val).fixed_ne _).toLinearMap.comp
    ((headMap C q F i).codRestrict _ (head_mem C q F i))

def evenTrace (i : Even q) : free C q F →ₗ[K] Layer K (2*price q i) :=
  (coordinates K _).toLinearMap.comp (evenForm C q F i)

theorem even_formula (i : Even q) (x : free C q F) :
    (q i.val).fixed * form K _ (evenTrace C q F i x) =
      form K (q i.val).v.l (F i.val (q i.val).v.l x.val) := by
  change (q i.val).fixed * form K _ (layerCoeff K _ (evenForm C q F i x).val) = _
  rw [form_of_coeff (evenForm C q F i x).property]
  exact unmul_formula (q i.val).fixed_ne (V:=forms K (2*price q i)) ⟨_,head_mem C q F i x⟩

end Cluster

end
end EPI.Quartet
