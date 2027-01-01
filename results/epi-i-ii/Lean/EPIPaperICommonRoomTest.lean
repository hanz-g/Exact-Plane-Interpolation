import EPIPaperICommonResidualRoom

/-! No vanishing assumption is necessary if the two errors fit the residual window. -/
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


variable {r₀ : ℤ}

private theorem shift_max (h k d j u w t l : ℤ) :
    d + max (h+j) (k+u-w) = max (h+(d+j)) (k+t-l+(d+u-t+l-w)) := by omega

theorem shifted_link (u : Lift.Prescribed F S) (nf : ¬ f ∣ s) (ns : ¬ s ∣ f)
    (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c) (hq : 0 < q) (hp : 0 < p)
    (h : FastTest F S R N D (TwoWeights.remainder D a c) q p a c r₀) :
    let T := TwoWeights.remainder D a c
    let df : ℤ := profileSize i C G D R q p a c (a-1)
    let ds : ℤ := profileSize i G C D N p q c a (c-1)
    let u : ℤ := profileSize i G C D N p q c a c
    let y := df + u - pair T slow + (euler T-euler D) - r₀
    ThroughArc v D (max (q*a) (p*c)) (linkedTarget v D T (df+ds) y) ∧
      (Room D T (df+ds+excess v (T-fast)) (y+excess v (T-slow)) →
        ExactOnDisk v D (max (q*a) (p*c))) := by
  intro T df ds w y
  obtain ⟨W,o,k⟩ := arc_after F S R N u hq hp
  obtain ⟨e,b⟩ := k.sharp F S R N nf ns d ha hc h
  suffices l : ThroughArc v D (max (q*a) (p*c)) (linkedTarget v D T (df+ds) y) from
    ⟨l,fun x => l.optimal d ((linked_iff _ _ _ _ _).mpr x)⟩
  refine ⟨W,o,e,fun n m => (b n m).trans_eq ?_⟩
  exact shift_max (h0 v (T-fast)) (h0 v (T-slow)) df ds w r₀ (pair T slow) (euler T-euler D)

end
end EPI.Incidence.Coble.TwoWeights.Disk
