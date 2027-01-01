import EPIPaperICommonEitherRestriction

/-! A single slow test suffices when its total dimension fits in the first branch. -/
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


variable {g : C.group → Coker v fast} {l' : G.group → Coker v slow}
  (F : Readings i C G X s g) (S : Readings i G C Y f l')
  (R : C.rows) (N : G.rows)


theorem omit_slow_predecessor (u : Lift.Prescribed F S) (nf : ¬ f ∣ s) (ns : ¬ s ∣ f)
    (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c) (hq : 0 < q) (hp : 0 < p)
    {m j : ℤ} (slow_test : (profileSize i G C D N p q c a c : ℤ) ≤ m)
    (fast_test : RanksFixed F D (TwoWeights.remainder D a c) q p a c j)
    (x : (h0 v (TwoWeights.remainder D a c-fast):ℤ) + m ≤ max 0 (euler D))
    (y : (h0 v (TwoWeights.remainder D a c-slow):ℤ) + m - j ≤ max 0 (euler D)) :
    ExactOnDisk v D (max (q*a) (p*c)) := by
  let T := TwoWeights.remainder D a c
  have z := slow_first F S N u nf ns d ha hc hq hp fast_test
    (es:=pair T slow - m) (by unfold T; rwa [sub_sub_cancel])
  have r := predecessor_le i G C D N p q a hc
  apply z.optimal d
  dsimp only [T]
  omega

theorem no_rank (u : Lift.Prescribed F S) (nf : ¬ f ∣ s) (ns : ¬ s ∣ f)
    (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c) (hq : 0 < q) (hp : 0 < p)
    (test :
      (h0 v (TwoWeights.remainder D a c-fast):ℤ) +
        profileSize i C G D R q p a c a + profileSize i G C D N p q c a (c-1) ≤ max 0 (euler D) ∨
      (h0 v (TwoWeights.remainder D a c-slow):ℤ) +
        profileSize i G C D N p q c a c + profileSize i C G D R q p a c (a-1) ≤ max 0 (euler D)) :
    ExactOnDisk v D (max (q*a) (p*c)) := by
  apply (either_restriction F S R N u nf ns d ha hc hq hp).optimal d
  omega

end
end EPI.Incidence.Coble.TwoWeights.Disk
