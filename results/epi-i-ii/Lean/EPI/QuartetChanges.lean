import EPI.QuartetInsertion

/-! Exact rank changes on every subset of odd centers of a single common collision, including the empty subset. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap
namespace Cluster

variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)
  [DecidableEq I]

def projected (i : Odd q) :
    (q i.val).Insert →ₗ[K] (Output q U ⧸ range (T C q F 0)) :=
  (range (T C q F 0)).mkQ.comp (insertion q U i)

omit [DecidableEq I] in
theorem rank_P [FiniteDimensional K V] (X : Finset (Odd q)) :
    finrank K ↥(⨆ i : X, range (restriction C q F i.val).dualMap) =
      finrank K (ker (T C q F 0)) - finrank K (strengthened (restriction C q F) X) :=
  restriction_rank _ _

theorem rank_Q [Fintype I] [FiniteDimensional K U] (Y : Finset (Odd q)) :
    finrank K ↥(⨆ i : Y, range (projected C q F i.val)) =
      coker (T C q F 0) - coker (relaxed (T C q F 0) (insertion q U) Y) :=
  insertion_rank (T C q F 0) (insertion q U) Y

abbrev Inputs (Y : Finset (Odd q)) := ∀ i : Y, (q i.val.val).Insert

def putMany (U : Type*) [AddCommGroup U] [Module K U] (Y : Finset (Odd q)) :
    Inputs q Y →ₗ[K] Output q U :=
  ∑ i : Y, (insertion q U i.val).comp (proj i)

theorem put_value (Y : Finset (Odd q)) (z : Inputs q Y) (i : Y) :
    (putMany q U Y z).2 i.val.val (q i.val.val).label = (q i.val.val).row (z i) := by
  let L : Output q U →ₗ[K] Row (q i.val.val).jets (q i.val.val).label.val :=
    { toFun := fun w => w.2 i.val.val (q i.val.val).label
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change L (putMany q U Y z) = _
  rw [putMany,LinearMap.sum_apply,map_sum,Finset.sum_eq_single i]
  · exact insertion_value (U:=U) q i.val (z i)
  · intro j _ e
    have h : i.val.val ≠ j.val.val := fun eq => e (Subtype.ext (Subtype.ext eq.symm))
    simp [L,insertion,h]
  · simp

theorem put_injective (Y : Finset (Odd q)) : Function.Injective (putMany q U Y) := by
  intro x y h
  funext i
  apply (q i.val.val).row_injective i.val.property.2
  rw [← put_value (U:=U) q Y x i,← put_value (U:=U) q Y y i,h]

theorem put_range (Y : Finset (Odd q)) :
    range (putMany q U Y) = insertionSpace (insertion q U) Y := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    rw [putMany,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    exact (le_iSup (fun t : Y => range (insertion q U t.val)) i)
      (mem_range_self _ (z i))
  · apply iSup_le
    intro i
    rintro _ ⟨z,rfl⟩
    refine ⟨Pi.single i z,?_⟩
    rw [putMany,LinearMap.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

theorem put_rank (Y : Finset (Odd q)) :
    finrank K (insertionSpace (insertion q U) Y) = ∑ i : Y, ((q i.val.val).v.core.h - 3) := by
  rw [← put_range,finrank_range_of_inj (put_injective q Y)]
  unfold Inputs
  let fin (i : Y) : Module.Finite K (q i.val.val).Insert := forms_finite _ _
  rw [finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := i.val.property.2
  exact (forms_rank K ((q i.val.val).v.core.h-4)).trans (by omega)

end Cluster

end
end EPI.Quartet
