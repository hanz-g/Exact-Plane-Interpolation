import EPIPaperICommonFinitePrescribed
import EPIPaperIResidualCriterion
import EPIPaperICommonFastIntersection

/-! Pick the slow extension, form its image on the entire fast curve, and only then choose the fast extension. -/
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


variable {ef es : ℤ}
omit [IsIntegral C.ideal.subscheme] [IsIntegral G.ideal.subscheme] in
theorem RanksFixed.choose (h : RanksFixed F D T q p a c ef) :
    ∃ R : C.rows, profileSize i C G D R q p a c (a-1) = 0 ∧
      FastTest F S R N D T q p a c ef := by
  have : Module.Finite K Γ(strict v T,⊤) := Module.Finite.equiv (planeEquiv i T).symm
  let φ := (along C (strict v T)).domRestrict (S.pass N D T p q c a)
  obtain ⟨R,t,m⟩ := h (LinearMap.range φ) (Module.Finite.range φ)
  refine ⟨R,t,?_⟩
  unfold FastTest
  dsimp only
  rw [LinearMap.range_comp]
  exact m

omit [IsIntegral C.ideal.subscheme] [IsIntegral G.ideal.subscheme] in
theorem arc_after (u : Lift.Prescribed F S) (hq : 0 < q) (hp : 0 < p) :
    ∃ W, centres (marksOf W) = v ∧ AllLevels F S R N W q p := by
  obtain ⟨_,_,_,_,_,_,k⟩ := u (Fin.castLEEmb (by decide))
  obtain ⟨W,t,_,h,_⟩ := k R N q p hq hp
  exact ⟨W,t.contacts.2.1.1,h⟩

def ThroughArc (v : Ten → K × K) (D : Div) (n : ℕ) (m : ℤ) : Prop :=
  ∃ W : Variables → PowerSeries K, centres (marksOf W) = v ∧
    ∃ e : Function.Injective (centres (marksOf W)), ∀ w : ℕ, n ≤ w →
      (finrank K (imageAt e D w) : ℤ) ≤ m

theorem slow_first (u : Lift.Prescribed F S) (nf : ¬ f ∣ s) (ns : ¬ s ∣ f)
    (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c) (hq : 0 < q) (hp : 0 < p)
    (rank : RanksFixed F D (TwoWeights.remainder D a c) q p a c ef)
    (slow_dim : (profileSize i G C D N p q c a c : ℤ) ≤ pair (TwoWeights.remainder D a c) slow - es) :
    let T := TwoWeights.remainder D a c
    ThroughArc v D (max (q*a) (p*c))
      (max ((h0 v (T-fast) : ℤ) + profileSize i G C D N p q c a (c-1))
        ((h0 v (T-slow):ℤ) + pair T slow - (ef + es))) := by
  intro T
  obtain ⟨R,d₀,r⟩ := rank.choose F S N
  obtain ⟨W,o,h⟩ := arc_after F S R N u hq hp
  obtain ⟨e,b⟩ := h.sharp F S R N nf ns d ha hc r
  refine ⟨W,o,e,fun w hw => ?_⟩
  have k := b w hw
  rw [d₀,Int.natCast_zero,zero_add] at k
  refine k.trans (max_le_max le_rfl ?_)
  unfold T
  omega

end
end EPI.Incidence.Coble.TwoWeights.Disk
