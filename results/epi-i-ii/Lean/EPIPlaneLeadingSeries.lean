import EPIPlaneLeadingClass

/-! After extension of scalars, the top symbol is still a combination of representatives in its marked class. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

open TwoWeights ShortContact

open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

open TangentBase (ConormalPair conormal_pair)

open Germ
open EPI.Mixed Filter Topology


open EPI.Elliptic
open scoped TensorProduct
variable {v : Ten → K × K} {f s : Bin K}
variable {Y : Actual v slow s} {D : Div} {P : Powers} {z : ℚ}

open EPIPaperI.ActualInitialWeightIdeals PowerSeries
variable {n o i j : ℕ} {S : Type u} [Field S]

variable [Algebra K S]

open LinearMap
open MvPolynomial (totalDegree_mul totalDegree_mul_of_isDomain restrictTotalDegree mem_restrictTotalDegree)
open scoped TensorProduct
variable {d m r : ℕ}

variable {ρ : Coord s →ₐ[K] PowerSeries S}

variable {B C H : Div} {u : Fin 2 → K}

variable {V : Submodule K (Fin (n+1) → Coord s)}

variable [Infinite K] {w : TestRow H → K}

theorem highest_series (g : Actual v H s) (d : 0 ≤ D.1)
    (e : V ≤ boundedFamily s D.1.toNat s.totalDegree n) (p : V ≤ charts g D w n)
    (a : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    {x : S ⊗[K] V} (ne : x ≠ 0) :
    ∃ j : Fin (n+1), let B := D-(j.val:ℤ) • H
      0 ≤ B.1 ∧ branchRead V ρ x j ∈ markedSpan v ρ B ∧ branchRead V ρ x j ≠ 0 := by
  classical
  let t := Finset.univ.filter (fun i => branchRead V ρ x i ≠ 0)
  have z : t.Nonempty := by
    by_contra b
    apply ne
    apply branchInjective V ρ a
    rw [map_zero]
    funext i
    exact Classical.byContradiction fun h => b ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let j := t.max' z
  have q : branchRead V ρ x j ≠ 0 := (Finset.mem_filter.mp (t.max'_mem z)).2
  have h (i : Fin (n+1)) (u : j < i) : branchRead V ρ x i = 0 := by
    by_contra b
    exact u.not_ge (Finset.le_max' t i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩))
  let B := D-(j.val:ℤ) • H
  have k (y : V) (r : ∀ i, j < i → y.val i = 0) (l : y.val j ≠ 0) :
      0 ≤ B.1 ∧ MarkedOrder v s B (y.val j) :=
    leading_class g d (e y.property) (p y.property) r l
  refine ⟨j,?_,?_,q⟩
  · by_contra b
    have y := descend_column a x j h ⊥ (fun v t => by
      have eq : v.val j = 0 := Classical.byContradiction fun z => b (k v t z).1
      rw [eq,map_zero]
      exact Submodule.zero_mem _)
    exact q (by simpa using y)
  apply descend_column a x j h
  intro y r
  by_cases b : y.val j = 0
  · rw [b,map_zero]
    exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨_,(k y r b).2,rfl⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
