import EPIPaperICommonFiniteFamily

/-! Geometric comparison on all finite thickenings of one arc. No vanishing or coprimality of the contact orders is required. -/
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


abbrev commonResidual (D T : Div) (q p a c : ℕ) :=
  F.pass R D T q p a c ⊓ S.pass N D T p q c a

def AllLevels (W : Variables → PowerSeries K) (q p : ℕ) : Prop :=
  ∃ e : Function.Injective (centres (marksOf W)),
    ∀ (D : Div) (a c w : ℕ), 0 ≤ D.1 → 0 < a → 0 < c → q*a ≤ w → p*c ≤ w →
      FiniteComparison e i D (TwoWeights.remainder D a c) f s a c w
        (commonResidual F S R N D (TwoWeights.remainder D a c) q p a c)
        (profileSize i C G D R q p a c (a-1)) (profileSize i G C D N p q c a (c-1))

theorem TestedArc.all_levels [Infinite K] (cop : IsRelPrime f s) {hq : 0 < q} {hp : 0 < p}
    (k : TestedArc i X Y H k J hq hp (g (C.cls R)) (l' (G.cls N)) W) :
    AllLevels F S R N W q p := by
  obtain ⟨e,_⟩ := k.residual.data
  obtain ⟨fx,sy,xt,yt,_⟩ := k.linked
  have h := k.contacts
  refine ⟨e,fun D a c w d ha hc wf ws => ?_⟩
  refine compare_jets e i X Y cop h.2.1.1 fx sy xt yt
    (h.2.2.2.2.1.trans (F.value _).symm) (h.2.2.2.2.2.trans (S.value _).symm)
    d hq hp ha hc wf ws (F.bound R _ _ _ _ _ _) (S.bound N _ _ _ _ _ _) ?_
  exact fun _ t => ⟨F.top R t.1,S.top N t.2⟩

end
end EPI.Incidence.Coble.TwoWeights.Disk
