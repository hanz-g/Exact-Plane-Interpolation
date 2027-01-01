import EPI.LiftCoefficient

/-! The first variation on the actual simultaneous central kernel. Any polynomial lift with the correct top form gives the same row. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Collision EPI.Leading LinearMap
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)

def tangent (q : Cluster K) := sites q.a q.b q.c q.d
def solution (q : Cluster K) (k : ℕ) := system q.v.w q.tangent k

theorem lifts (x : ker (T C q F 0)) (i : I) (k : ℕ) :
    ∃ f : R K, f ∈ (q i).solution k ∧ top k f = form K k (F i k x.val) := by
  have z := ((central C q F x.val).mp x.property).2 i k
  unfold allowed at z
  rw [← (q i).v.local_symbol (q i).general,symbol,filtered_step] at z
  exact z

theorem variation (x : V) (i : I) (j : Fin (q i).v.cutoff)
    (hf : f ∈ (q i).solution (j.val+1)) (he : top (j.val+1) f = form K (j.val+1) (F i (j.val+1) x)) :
    (T C q F 1 x).2 i j =
      (q i).pace.speed • (- (symbolKernel (q i).jets j.val).mkQ (layerCoeff K j.val f)) := by
  rw [derivative]
  change (q i).pace.speed • ((EPI.Collision.split (q i).jets).reduced (F i) (q i).v.cutoff 1 x j) = _
  rw [Split.derivative]
  exact congrArg ((q i).pace.speed • ·) (negative_term (q i).v.w (q i).tangent
    (EPI.Collision.split (q i).jets) (F i (j.val+1) x) hf he)

theorem variation_zero (x : ker (T C q F 0)) (i : I) (j : Fin (q i).v.cutoff)
    (hj : j.val+1 < (q i).v.l) : (T C q F 1 x.val).2 i j = 0 := by
  have z := ((central C q F x.val).mp x.property).2 i (j.val+1)
  unfold allowed at z
  rw [Diagram.target,ite_eq_left hj,Submodule.mem_bot] at z
  have e := variation C q F x.val i j (f:=0) (zero_mem _) (by rw [map_zero,z])
  simp only [map_zero,neg_zero,smul_zero] at e
  exact e

theorem variation_critical (x : V) (i : Odd q)
    (hf : f ∈ (q i.val).solution (q i.val).v.l)
    (he : top (q i.val).v.l f = form K (q i.val).v.l (F i.val (q i.val).v.l x)) :
    (T C q F 1 x).2 i.val (q i.val).label =
      (q i.val).pace.speed • (- (symbolKernel (q i.val).jets ((q i.val).v.l-1)).mkQ
        (layerCoeff K ((q i.val).v.l-1) f)) := by
  have e : (q i.val).label.val + 1 = (q i.val).v.l := by
    have := i.property.2
    change (q i.val).v.l - 1 + 1 = _
    unfold Diagram.l
    omega
  exact variation C q F x i.val (q i.val).label (e.symm ▸ hf) (by rw [e];exact he)

end Cluster

end
end EPI.Quartet
