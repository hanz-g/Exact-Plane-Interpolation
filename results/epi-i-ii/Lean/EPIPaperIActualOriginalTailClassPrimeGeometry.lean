import EPI.TailResidualFrame
import EPIPaperIPropositionFourOne
import EPI.CobleNullPrime

/-! The numerical residual-frame prime test on the original marked Coble surface of I §11. -/
namespace EPI.Incidence.Coble.ActualTail
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Incidence.Marked
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.MarkedSlice
open EPIOneMarkedRees
open EPI.Incidence.Image

def actualTailClass (A : Div) : EPI.Tail.Class :=
  ⟨A.1,A.2 0,fun i => A.2 i.succ⟩

theorem actual_tail_class_injective : Function.Injective actualTailClass := by
  intro A B h
  refine Prod.ext (congrArg EPI.Tail.Class.d h) (funext fun j => ?_)
  refine Fin.cases ?_ (fun i => ?_) j
  · exact congrArg EPI.Tail.Class.m h
  · exact congrArg (fun C : EPI.Tail.Class => C.n i) h

theorem actual_tail_class_inner (A B : Div) :
    (actualTailClass A).inner (actualTailClass B) = pair A B := by
  unfold EPI.Tail.Class.inner pair actualTailClass
  rw [Fin.sum_univ_succ (f:=fun i : Ten => A.2 i * B.2 i)]
  ring

theorem actual_tail_class_k (A : Div) : (actualTailClass A).k = Kdot A := by
  rw [k_formula, Fin.sum_univ_succ (f:=fun i : Ten => A.2 i)]
  unfold EPI.Tail.Class.k EPI.Tail.Class.total actualTailClass
  ring

theorem actual_tail_class_sq (A : Div) : (actualTailClass A).sq = norm A := by
  rw [← EPI.Tail.Class.self, actual_tail_class_inner]
  rfl

theorem actual_tail_class_v (A : Div) : (actualTailClass A).v = norm (projection A) := by
  rw [EPI.Tail.Class.v,actual_tail_class_sq,actual_tail_class_k,projected_square]

theorem actual_tail_class_minusK (A : Div) :
    actualTailClass (A-canonical) = (actualTailClass A).minusK := by
  simp only [actualTailClass,EPI.Tail.Class.minusK,EPI.Tail.Class.mk.injEq]
  refine ⟨?_,?_,funext fun i => ?_⟩
  · simp [canonical]
  · simp [canonical]
  · simp [canonical]

theorem actual_tail_class_projection (A : Div) :
    actualTailClass (projection A) = (actualTailClass A).projection := by
  rw [EPI.Tail.Class.projection,actual_tail_class_k]
  simp only [actualTailClass,EPI.Tail.Class.mk.injEq]
  refine ⟨projection_degree A,?_,funext fun i => ?_⟩
  · simp [projection,canonical,sub_eq_add_neg]
  · simp [projection,canonical,sub_eq_add_neg]

theorem actual_tail_class_ray_times (n : ℤ) :
    actualTailClass (n • Cusp.ray) = EPI.Tail.Class.F.times n := by
  simp only [actualTailClass,EPI.Tail.Class.F,EPI.Tail.Class.times,EPI.Tail.Class.mk.injEq]
  refine ⟨?_,?_,funext fun i => ?_⟩
  · simp [Cusp.ray,Cusp.systemClass]
  · simp [Cusp.ray,Cusp.systemClass]
  · simp [Cusp.ray,Cusp.systemClass]

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
  {f s : Bin (Geometric K)} {P : Fin 2 → Geometric K} {T : FastContacts.Family e v f}

theorem actual_original_tail_prime_geometry (H : LocalModel e v f s P T)
    {A : Div} (c : Component v A) :
    (actualTailClass A).PrimeGeometry := by
  have h := H.rigid.1.strict_bound.component c
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rw [actual_tail_class_k]
    change 0 < A.1 - 3 * Kdot A
    rw [← projection_degree]
    exact h.1
  · rw [actual_tail_class_v]
    exact h.2
  · rw [actual_tail_class_sq,actual_tail_class_k]
    exact c.adjunction (H.rigid.1.marks.inj (sites_injective e))
  · intro hk hz
    rw [actual_tail_class_k] at hk ⊢
    rw [actual_tail_class_v] at hz
    exact (Component.null_prime H.rigid.1.marks H.rigid.1.strict_bound c hk hz).2.1
  · intro n hn hRay
    rw [← actual_tail_class_projection,← actual_tail_class_ray_times] at hRay
    have hRay' : projection A = n • Cusp.ray := actual_tail_class_injective hRay
    rw [← Int.toNat_of_nonneg hn.le,natCast_zsmul] at hRay'
    rw [actual_tail_class_k]
    exact H.rigid.1.exclude c hRay'

end
end EPI.Incidence.Coble.ActualTail
