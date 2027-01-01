import EPIEllipticDetectRows
import EPIEllipticFrameEmbedding

/-! Finite rectangular tests commute with every centered transverse change, uniformly in the frame. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries Module LinearMap
open scoped TensorProduct Classical
variable {S : Type*} [Field S] {L : Type*} [Field L] [Algebra S L]
    {V : Type*} [AddCommGroup V] [Module S V] {n : ℕ} {m : ℕ → ℤ}

def cutRows (n r : ℕ) : Rows S n →ₗ[S] (Fin (n+1) → Fin r → S) :=
  LinearMap.pi fun i => LinearMap.pi fun k =>
    (coeff k.val).comp (LinearMap.proj i)

theorem agree_iff {x y : Rows S n} {r : ℕ} :
    AgreeThrough r x y ↔ cutRows n r x = cutRows n r y := by
  constructor
  · intro e
    exact funext fun i => funext fun k => e i k k.isLt
  exact fun h i k t => congrFun (congrFun h i) ⟨k,t⟩

theorem LocalChange.rectangular {v g : PowerSeries (PowerSeries S)}
    (w : LocalChange v g) {x : Rows S n} {r : ℕ}
    (h : cutRows n r (pullFrame n v g x) = 0) (i : Fin (n+1)) (k : ℕ) (t : k < r) :
    coeff k (x i) = 0 := by
  have s : Stair n (fun _ => (r:ℤ)) := by intro _ _ _ _; dsimp; omega
  have f : FlatJet n (fun _ => (r:ℤ)) (combineRows n (chartEntry v g) (fromTop x)) := by
    intro j a u b
    exact congrFun (congrFun h ⟨j,by omega⟩) ⟨u,Int.ofNat_lt.mp b⟩
  have d := ((w.frame n).invariant s).mp f (n-i.val) (by omega) k (Int.ofNat_lt.mpr t)
  unfold fromTop at d
  rwa [show (⟨n-(n-i.val),by omega⟩ : Fin (n+1)) = i from Fin.ext (by simp; omega)] at d

end
end EPI.Elliptic
