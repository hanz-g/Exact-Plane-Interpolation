import EPIPaperICommonEffectiveZeroComparison093
import EPIPaperICommonApplicationOrderTwoPeriod

/-! I, §10.1. From the normalized model to both actual ranks on every nonsplit row. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image

open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar TopologicalSpace
variable {a : ℤ} {n : ℕ} {w : ℝ}



open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {F : Type u} [Field F] [CharZero F] {S : Type u} [Field S] [Algebra (LaurentSeries F) S]
attribute [local instance] discreteK discreteK'

attribute [local instance] laurentRank
open scoped Valued
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff)
open LineBundleClass

section
/-! Normalize the actual period once, then read the required ramification at each step. -/
open EPI.Elliptic.MarkedCubic
variable [Algebra.IsAlgebraic (LaurentSeries F) S] [IsAlgClosed S]

def MarkedRows.ZeroModel (D : Div) : Prop :=
  ∃ c : A.zeroFrames D, c.Simple ∧
    ∃ (F : Type u) (_ : Field F) (_ : CharZero F) (S : Type u) (_ : Field S)
      (_ : Algebra (LaurentSeries F) S), ∀ t : ℕ, 0 < t →
        ∃ u : Torus F D, c.Carries S 0 (nome F t) (u.root^2) (unitMap (includePS F) u.line)

theorem MarkedRows.zero_step (c : A.zeroFrames D) {u : Torus F D}
    (j : c.Carries S 0 (EPI.Elliptic.parameter F ^ 2) (u.root^2) (unitMap (includePS F) u.line)) {t : ℕ} (v : 0 < t) :
    ∃ u' : Torus F D, c.Carries S 0 (nome F t)
      (u'.root^2) (unitMap (includePS F) u'.line) := by
  have a : (2:ℕ) ≠ 0 := by decide
  have r : 2*t ≠ 0 := mul_ne_zero a v.ne'
  have eq : Units.map (ramify (K:=F) r).toMonoidHom (EPI.Elliptic.parameter F ^ 2) = nome F t := by
    have w : Units.map (ramify (K:=F) r).toMonoidHom (EPI.Elliptic.parameter F) =
        EPI.Elliptic.parameter F ^ (2*t) :=
      Units.ext (by rw [Units.val_pow_eq_pow_val];exact ramify_parameter r F)
    have e : 2*t*2 = 4*t := by omega
    rw [map_pow,w,← pow_mul,e,nome,← zpow_natCast,Nat.cast_mul,Nat.cast_ofNat]
  obtain ⟨g,h⟩ := extend_ramify (K:=F) r S
  have e : ‖((Units.map (ramify (K:=F) r).toMonoidHom (EPI.Elliptic.parameter F ^ 2) : (LaurentSeries F)ˣ)
      : LaurentSeries F)‖ < 1 := by
    rw [eq]
    exact small_nome F v
  have k := LineAtlas.Carries.transfer j (ramify r) (ramify_continuous r F) g h e
  rw [eq,ramify_root,ramify_line] at k
  exact ⟨pullLabels r u,k⟩

variable [IsAlgClosed F]
theorem MarkedRows.zero_order_two {c : A.zeroFrames D} (d : c.Simple)
    {q : (LaurentSeries F)ˣ} (h : ‖(q:(LaurentSeries F))‖ = ‖(EPI.Elliptic.parameter F).val‖^2)
    {u : Torus F D} (t : c.Carries S 0 q (u.root^2)
      (unitMap (includePS F) u.line)) : A.ZeroModel D := by
  obtain ⟨e,w⟩ := quadratic_period q h
  have k : ‖(↑(Units.map (reparam e).toMonoidHom q) : (LaurentSeries F))‖ < 1 := by
    rw [w,Units.val_pow_eq_pow_val,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (Valued.toNormedField.norm_lt_one_iff.mpr (v_parameter F))
      (by decide : 2 ≠ 0)
  have hc := ball_continuous (reparam e) q.ne_zero k (fun _ => reparam_ball e)
  obtain ⟨g,hg⟩ := extend_field (V:=S) ((algebraMap (LaurentSeries F) S).comp (reparam e))
  have a := LineAtlas.Carries.transfer t (reparam e) hc g hg k
  rw [w,move_root,move_line] at a
  exact ⟨c,d,F,inferInstance,inferInstance,S,inferInstance,inferInstance,
    fun _ v => A.zero_step c (u:=moveLabels e u) a v⟩
end

section
/-! Both ranks on the original elliptic curve from its normalized model, x negative. -/
/-- For the signed case it is the larger of the two systems
which always has at least two steps, including b=2. -/
theorem MarkedRows.effective_negative (q : Nonnegative D)
    (e : EffectiveInput a (EPI.Mixed.numbers D).x n w) (x : (EPI.Mixed.numbers D).x < 0)
    (o : EPI.Elliptic.Both D a n w)
    (t : A.ZeroModel D) (N : A.G.rows) (r : A.G.cls N ≠ 0) :
    EllipticConclusion A.i N D A.C a (n+1) w := by
  obtain ⟨c,b,F,f₀,f₁,S,s₀,s₁,d⟩ := t
  let t := (-(EPI.Mixed.numbers D).x).toNat
  have e₀ : -(t:ℤ) = (EPI.Mixed.numbers D).x := by unfold t;omega
  have ht : 0 < t := by omega
  obtain ⟨y⟩ := A.unshift e₀
  have p := e.tests.squares
  have g : Balanced (n+1) (((n+1:ℕ):ℤ)-2*(EPI.Mixed.numbers D).x)
      (EPI.Elliptic.higher a (EPI.Mixed.numbers D).x n w) := by
    simpa only [Nat.cast_add_one] using p.large
  obtain ⟨i,h⟩ := d _ (step_pos p.small e.b)
  obtain ⟨j,l⟩ := d _ (step_pos g (by omega))
  have m := scalar_vanish i p.small e.b (o.units e.tests e.b (i.data n)).1
  have v : Vanishing j (n+1) (EPI.Elliptic.higher a (EPI.Mixed.numbers D).x n w) := by
    apply scalar_vanish j g (by omega)
    simpa only [large,UnitTest,Torus.data,Nat.cast_add_one] using
      (o.units e.tests e.b (j.data n)).2
  have t₀ := A.finite_test_signed q e.b (c.shift y) (c.shift_simple y b)
    (A.zero_reads q e₀ ht e.b c b h p.small y) m p.small
  have hn : 0 < n+1 := by omega
  have t₁ := A.finite_test_signed q hn (c.shift y) (c.shift_simple y b)
    (A.zero_reads q e₀ ht hn c b l g y) v g
  exact A.three_lines q (A.neq_of_test_signed q (by have := e.b;omega) (c.shift y) g t₁)
    (range_effective e) (c.shift y) t₀ t₁ N r
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
