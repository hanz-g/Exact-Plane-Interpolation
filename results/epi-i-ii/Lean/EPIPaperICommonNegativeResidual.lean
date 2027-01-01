import EPIPaperICommonLinkOnCurves

/-! If the signed residual has negative plane degree, nothing can be restored. -/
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

variable {i : Function.Injective v} {C : Realized K (strict v fast)}
    {G : Realized K (strict v slow)} {X : Actual v fast f} {Y : Actual v slow s}
    [IsIntegral C.ideal.subscheme] [IsIntegral G.ideal.subscheme]


open MvPolynomial



theorem restored_bot (X : Actual v fast f) (Y : Actual v slow s)
    (d : 0 ≤ D.1) (t : (TwoWeights.remainder D a c).1 < 0)
    (P : Submodule K Γ(strict v (TwoWeights.remainder D a c),⊤)) :
    restored e i D (TwoWeights.remainder D a c) f s a c P = ⊥ := by
  have j : Function.Injective (plane e D) :=
    (sections (centres b) D).subtype_injective.comp (planeEquiv e D).injective
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨r,_,h⟩ := hz
  change f^a * s^c * (planeEquiv i _ r).val = plane e D z at h
  apply j
  rw [map_zero]
  by_contra n
  have hZ := (X.power a).mul (Y.power c)
  have ne := right_ne_zero_of_mul (mt (h.symm.trans ·) n)
  have u := (mem_sections.mp (planeEquiv e D z).property).1
  change (plane e D z).totalDegree ≤ D.1.toNat at u
  rw [← h,totalDegree_mul_of_isDomain hZ.nz ne] at u
  rw [TwoWeights.remainder, Prod.fst_sub] at t
  have := hZ.degree
  omega

theorem FiniteComparison.negative (X : Actual v fast f) (Y : Actual v slow s)
    (d : 0 ≤ D.1) (t : (TwoWeights.remainder D a c).1 < 0)
    {P : Submodule K Γ(strict v (TwoWeights.remainder D a c),⊤)} {d₁ d₂ : ℕ}
    (h : FiniteComparison e i D (TwoWeights.remainder D a c) f s a c w P d₁ d₂) :
    finrank K (imageAt e D w) ≤ d₁ + d₂ := by
  have g := h.codim
  rw [restored_bot e X Y d t,inf_bot_eq,finrank_bot,zero_add] at g
  exact g

end
end EPI.Incidence.Coble.TwoWeights.Disk
