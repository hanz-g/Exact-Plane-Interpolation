import EPIPaperICommonLineDimensions

/-! The actual residual target on each curve costs at most the top dimension less the predecessor. -/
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
open EPI.PolynomialJet
variable {i : Function.Injective v} {C : Realized K (strict v A)} {B₀ : Realized K (strict v B)}
  {σ : TestRow A → K} {Y : Actual v A f}



variable [IsIntegral C.ideal.subscheme] (F : PlaneAtlas i C B₀ Y D T s σ)

omit [IsIntegral C.ideal.subscheme] in
theorem PlaneAtlas.nonzero (n : ¬ f ∣ s) :
    F.chart.φ (res f s) ≠ 0 :=
  fun h => n (res_zero.mp (F.chart.faithful (h.trans (map_zero F.chart.φ).symm)))

theorem PlaneAtlas.rank_top (R : C.rows) (n : ¬ f ∣ s) (q p a c : ℕ) :
    Module.Finite K (F.subspace R q p a c) ∧
    finrank K (F.subspace R q p a c) ≤
      finrank K (BinaryFrame.Bspace C R B₀.ideal (markedLine (separate i) D) q p a c a) := by
  have := curve_proper C
  have fb := BinaryFrame.finite_B C R B₀.ideal (markedLine (separate i) D) q p a c a
  have := BinaryFrame.nonempty_of_section (F.nonzero n)
  exact @BinaryFrame.residual_rank _ _ a K _ _ (conormalBundle C.cartier)
    (BinaryFrame.onCurve C (markedLine (separate i) D))
    (BinaryFrame.onCurve C (markedLine (separate i) T)) _
    F.chart.ref.good.projects.choose F.chart.ref.affine F.chart.ref.twist F.residual
    _ (pow_ne_zero c (F.nonzero n)) _ fb

theorem PlaneAtlas.rank_plus (R : C.rows) (n : ¬ f ∣ s) (q p c : ℕ) (ha : 0 < a) :
    finrank K (F.subspace R q p a c) + profileSize i C B₀ D R q p a c (a-1) ≤
      profileSize i C B₀ D R q p a c a := by
  have := curve_proper C
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  exact (Nat.add_le_add_right (F.rank_top R n q p (m+1) c).2 _).trans_eq
    (BinaryFrame.dim_B C R B₀.ideal (markedLine (separate i) D) q p (m+1) c m)

end
end EPI.Incidence.Coble.TwoWeights.Disk
