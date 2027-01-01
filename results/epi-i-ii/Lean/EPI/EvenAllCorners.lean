import EPI.EvenIndex

/-! Simultaneous version of (7.6) for all the strengthened and relaxed
systems, also allowing both modifications at once. -/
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

variable [Fintype I] [DecidableEq I]

def modified (A B : Finset (Odd q)) :=
  corner (singlesMore C q F A B) q (jetsMore q F B)

variable [CharZero K] [FiniteDimensional K V]

theorem all_corners :
    ∃ u : Arrangement q, ∀ A B : Finset (Odd q),
      k (singlesMore C (rebase q u) F A B) (rebase q u) (jetsMore (rebase q u) F B) =
      modified C q F A B := by
  let D := Finset (Odd q) × Finset (Odd q)
  let H := fun t : D => singlesMore C q F t.1 t.2
  let G := fun t : D => jetsMore q F t.2
  let h (t : D) : FiniteDimensional K (V × Inputs q t.2) := by
    let a (i : t.2) : Module.Finite K (q i.val.val).Insert := forms_finite _ _
    unfold Inputs
    infer_instance
  obtain ⟨u,e⟩ := simultaneous_maximum q (D:=D)
    (A:=fun t => V × Inputs q t.2) (B:=fun t => U × Raised q t.1) H G
  refine ⟨u,fun A B => ?_⟩
  exact (congrArg (fun P => k (singlesMore C q F A B) (rebase q u) P)
    (more_unchanged q F B u)).trans (e (A,B))

end Cluster

end
end EPI.Quartet
