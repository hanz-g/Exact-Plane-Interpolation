import EPIPaperICommonPropositionThreeTwo

/-! A one-restriction bound. No rank or incidence hypothesis on the opposite curve. -/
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

theorem PlaneAtlas.one_bound (R : C.rows) (n : ¬ f ∣ s) (q p c : ℕ)
    (ha : 0 < a) (d : 0 ≤ T.1) {P : Submodule K Γ(strict v T,⊤)}
    (k : P ≤ F.allowed R q p a c) :
    finrank K P + profileSize i C B₀ D R q p a c (a-1) ≤
      h0 v (T-A) + profileSize i C B₀ D R q p a c a := by
  have : Module.Finite K Γ(strict v T,⊤) := Module.Finite.equiv (planeEquiv i T).symm
  have b := (F.rank_top R n q p a c).1
  have u := (Submodule.finrank_mono k).trans
    (EPI.Tail.slow_preimage (along C (strict v T)) (F.subspace R q p a c))
  rw [F.dim_kernel n d] at u
  have v := F.rank_plus R n q p c ha
  omega

theorem predecessor_le (i : Function.Injective v) (C : Realized K (strict v A))
    (B₀ : Realized K (strict v B)) (D : Div) (R : C.rows) (q p c : ℕ) (ha : 0 < a) :
    profileSize i C B₀ D R q p a c (a-1) ≤ profileSize i C B₀ D R q p a c a := by
  have := curve_proper C
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  exact (Nat.le_add_left _ _).trans_eq
    (BinaryFrame.dim_B C R B₀.ideal (markedLine (separate i) D) q p (m+1) c m)

end
end EPI.Incidence.Coble.TwoWeights.Disk
