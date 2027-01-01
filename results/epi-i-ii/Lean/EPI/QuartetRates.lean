import EPI.QuartetMoving

/-! Odd labels move with the chosen nonzero speeds. All other labels
move at order two and make no contribution to the first derivative. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision EPI.Matching LinearMap Filter
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)
  (r : ∀ i, Motion (q i))
  [DecidableEq I]

def speeds (a : Odd q → K) (h : ∀ i, a i ≠ 0) (j : I) : Scale K :=
  if e : (q j).v.core.even = false ∧ 4 ≤ (q j).v.core.h then
    ⟨1,by decide,a ⟨j,e⟩,h _⟩
  else ⟨2,by decide,1,one_ne_zero⟩

def part (U : Type*) [AddCommGroup U] [Module K U] (i : Odd q) :
    V →ₗ[K] Output q U :=
  (inr K U _).comp ((single K (fun j => Rows (q j).jets (q j).v.cutoff) i.val).comp
    ((r i.val).drift (F i.val)))

def contribution (i : Odd q) :
    ker (T C q F 0) →ₗ[K] (Output q U ⧸ range (T C q F 0)) :=
  (range (T C q F 0)).mkQ.comp ((part q F r U i).comp (ker (T C q F 0)).subtype)

variable [Fintype I] (a : Odd q → K) (h : ∀ i, a i ≠ 0)

theorem speeds_sum (x : V) (j : I) :
    (speeds q a h j).speed • (r j).drift (F j) x =
      ∑ i : Odd q, a i • (part q F r U i x).2 j := by
  by_cases e : (q j).v.core.even = false ∧ 4 ≤ (q j).v.core.h
  · let b : Odd q := ⟨j,e⟩
    rw [Finset.sum_eq_single b]
    · simp [speeds,e,Scale.speed,part,b]
    · intro i _ l
      have u : j ≠ i.val := fun t => l (Subtype.ext t.symm)
      simp [part,u]
    simp
  rw [Finset.sum_eq_zero]
  · simp [speeds,e,Scale.speed]
    exact zero_smul K ((r j).drift (F j) x)
  intro i _
  have u : j ≠ i.val := by rintro rfl;exact e i.property
  simp [part,u]

theorem derivative_sum :
    aligned C q F r (speeds q a h) 1 = ∑ i : Odd q, a i • part q F r U i := by
  apply LinearMap.ext
  intro x
  rw [aligned_linear,LinearMap.sum_apply]
  apply Prod.ext
  · simp [Prod.fst_sum,part]
  funext j
  rw [Prod.snd_sum,Finset.sum_apply]
  exact speeds_sum (U:=U) q F r a h x j

end Cluster

end
end EPI.Quartet
