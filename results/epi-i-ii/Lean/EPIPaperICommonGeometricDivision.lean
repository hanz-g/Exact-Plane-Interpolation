import EPIPaperICommonArcSurface
import EPIPaperICommonSymmetricGeometricTests

/-! Promote the result to any proven geometric target. Both restrictions still come from the one divided section. No positive degree is required of the residual class. -/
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

open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
variable {H : Germ.Chart} {k : Ten × Fin 2} {J : Columns K}
variable {U : Coker v fast} {V : Coker v slow}

open EPI.ActualNormalConnecting
open BinaryFrame (OnDivisor Wspace LineFrame target obey along)
attribute [local instance] overClosed

def GeometricDivision (e : Function.Injective (centres b)) (i : Function.Injective v)
    (D T : Div) (f s : Bin K) (a c : ℕ) (P : Submodule K Γ(strict v T,⊤)) : Prop :=
  (∃! L : specialized e D →ₗ[K] P, Function.Injective L ∧
    ∀ g, plane e D g.val = f^a * s^c * (planeEquiv i T (L g).val).val) ∧
  genericDim (ordersOf D) (D.1.toNat+1) ≤ finrank K P

theorem widen (i : Function.Injective v) (hf : f ≠ 0) (hs : s ≠ 0)
    {A : Submodule K (Coord f)} {B : Submodule K (Coord s)}
    (k : DividesInto e i D T f s a c A B)
    {P : Submodule K Γ(strict v T,⊤)} (h : constrained i T f s A B ≤ P) :
    GeometricDivision e i D T f s a c P := by
  obtain ⟨⟨j,⟨m,q⟩,_⟩,b⟩ := k
  let u := (Submodule.inclusion h).comp j
  have y : Function.Injective u := (Submodule.inclusion_injective h).comp m
  have : Module.Finite K Γ(strict v T,⊤) := Module.Finite.equiv (planeEquiv i T).symm
  refine ⟨⟨u,⟨y,q⟩,?_⟩,b.trans (Submodule.finrank_mono h)⟩
  intro g t
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  apply (planeEquiv i T).injective
  apply Subtype.ext
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero a hf) (pow_ne_zero c hs))
    ((t.2 z).symm.trans (q z))

end
end EPI.Incidence.Coble.TwoWeights.Disk
