import EPI.EvenStack

/-! The relaxed equations are encoded by adding the insertion columns
to the unquotiented layers before taking the central matrix. -/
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

def extraColumns : Inputs q B →ₗ[K] (I → Jets K) :=
  ∑ i : B, (single K (fun _ => Jets K) i.val.val).comp
    (((q i.val.val).extraLayer).comp (proj i))

theorem collect_all (z : Inputs q B) :
    collect q (extraColumns q B z) = (putMany q U B z).2 := by
  rw [extraColumns,putMany,LinearMap.sum_apply,LinearMap.sum_apply,map_sum,Prod.snd_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact collect_extra q i.val (z i)

theorem put_fst (z : Inputs q B) : (putMany q U B z).1 = 0 := by
  simp [putMany,insertion,LinearMap.sum_apply,Prod.fst_sum]

abbrev Raised := ∀ i : A, Layer K (q i.val.val).v.l

def upperEquations : V →ₗ[K] U × Raised q A :=
  C.prod (LinearMap.pi (fun i => F i.val.val (q i.val.val).v.l))

def singlesMore : V × Inputs q B →ₗ[K] U × Raised q A :=
  (upperEquations C q F A).comp (fst K V _)

def jetsMore (i : I) (j : ℕ) : V × Inputs q B →ₗ[K] Layer K j :=
  (F i j).coprod (((proj j).comp (proj i)).comp (extraColumns q B))

theorem jetsMore_value (x : V) (z : Inputs q B) :
    (fun i j => jetsMore q F B i j (x,z)) = (fun i j => F i j x) + extraColumns q B z := rfl

end Cluster

end
end EPI.Quartet
