import EPIPaperICommonSpecialized

/-! Lift the two constrained plane traces to an injection of actual sections. Cancellation fixes the map independently of the witnesses. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

open CentralJets Cusp Germ MarkedCharts

attribute [local instance 2100] Field.toCommRing
variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

def constrained (i : Function.Injective v) (T : Div) (f s : Bin K)
    (U : Submodule K (Coord f)) (V : Submodule K (Coord s)) :=
  (both v T f s U V).comap (planeEquiv i T).toLinearMap

def DividesInto (e : Function.Injective (centres b)) (i : Function.Injective v)
    (D T : Div) (f s : Bin K) (a c : ℕ)
    (U : Submodule K (Coord f)) (V : Submodule K (Coord s)) : Prop :=
  (∃! L : specialized e D →ₗ[K] constrained i T f s U V, Function.Injective L ∧
    ∀ g, plane e D g.val = f^a * s^c * (planeEquiv i T (L g).val).val) ∧
  genericDim (ordersOf D) (D.1.toNat+1) ≤ finrank K (constrained i T f s U V)

theorem linear_division (i : Function.Injective v)
    {U : Submodule K (Coord f)} {V : Submodule K (Coord s)}
    (hf : f ≠ 0) (hs : s ≠ 0) (L : extending D b →ₗ[K] sections v T)
    (h : Function.Injective L)
    (r : ∀ g, g.val = f^a * s^c * (L g).val ∧ L g ∈ both v T f s U V) :
    DividesInto e i D T f s a c U V := by
  let E := specializePlane e D
  let M := planeEquiv i T
  let k : specialized e D →ₗ[K] constrained i T f s U V :=
    (M.symm.toLinearMap.comp (L.comp E.toLinearMap)).codRestrict _ fun x => by
      change M (M.symm (L (E x))) ∈ both v T f s U V
      rw [M.apply_symm_apply]
      exact (r _).2
  have km (z) : M (k z).val = L (E z) := M.apply_symm_apply _
  have inj : Function.Injective k := by
    intro z u e'
    apply E.injective
    apply h
    rw [← km,← km,e']
  have eq (z) : plane e D z.val = f^a * s^c * (M (k z).val).val := by
    rw [km]
    exact (r (E z)).1
  have : Module.Finite K Γ(strict v T,⊤) := Module.Finite.equiv M.symm
  refine ⟨⟨k,⟨inj,eq⟩,?_⟩,(specialized_dim e D).2.trans
    (LinearMap.finrank_le_finrank_of_injective inj)⟩
  intro j hj
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  apply M.injective
  apply Subtype.ext
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero a hf) (pow_ne_zero c hs))
    ((hj.2 z).symm.trans (eq z))

end
end EPI.Incidence.Coble.TwoWeights.Disk
