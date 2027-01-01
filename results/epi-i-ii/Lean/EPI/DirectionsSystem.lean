import EPI.DirectionsEliminate

/-! The unaugmented section space on the plane, with fixed directions.
Raising means one additional zero jet, at even or at odd centers. -/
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

variable [DecidableEq I] (A B : Finset (Odd q))

variable (J : Finset (Even q))

def directionSpace : Submodule K V where
  carrier := {x | C x = 0 ∧
    (∀ i : A, F i.val.val (q i.val.val).v.l x = 0) ∧
    (∀ i ∈ J, F i.val (q i.val).v.l x = 0) ∧
    ∀ i j, form K j (F i j x) ∈ openRow q B i j}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨a,b,c,d⟩ ⟨e,f,g,h⟩
    exact ⟨by rw [map_add,a,e,add_zero],fun i => by rw [map_add,b i,f i,add_zero],
      fun i hi => by rw [map_add,c i hi,g i hi,add_zero],fun i j => by
        rw [map_add,map_add];exact add_mem (d i j) (h i j)⟩
  smul_mem' := by
    rintro t x ⟨a,b,c,d⟩
    exact ⟨by rw [map_smul,a,smul_zero],fun i => by rw [map_smul,b i,smul_zero],
      fun i hi => by rw [map_smul,c i hi,smul_zero],fun i j => by
        rw [map_smul,map_smul];exact Submodule.smul_mem _ _ (d i j)⟩

abbrev expanded := free (singlesMore C q F A B) q (jetsMore q F B)
abbrev subspace := zerosOn (K:=K) (V:=expanded C q F A B)
  (S:=fun i : Even q => Layer K (2*price q i)) (evenTrace (singlesMore C q F A B) q (jetsMore q F B)) J

theorem expanded_iff (x : V) (z : Inputs q B) :
    (x,z) ∈ expanded C q F A B ↔ C x = 0 ∧
    (∀ i : A, F i.val.val (q i.val.val).v.l x = 0) ∧
    ∀ i j, form K j (jetsMore q F B i j (x,z)) ∈ (q i).loose j := by
  rw [expanded,free_iff]
  apply Iff.intro
  · rintro ⟨e,h⟩
    exact ⟨congrArg Prod.fst e,fun i => congrArg (fun w => w.2 i) e,h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨Prod.ext a (funext b),h⟩

theorem subspace_iff (x : expanded C q F A B) :
    x ∈ subspace C q F A B J ↔ ∀ i ∈ J, F i.val (q i.val).v.l x.val.1 = 0 := by
  rw [subspace,zero_conditions]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  let l := (q i.val).v.l
  change F i.val l x.val.1 + extraColumns q B x.val.2 i.val l = 0 ↔ _
  rw [extra_even,Pi.zero_apply,add_zero]

end Cluster

end
end EPI.Quartet
