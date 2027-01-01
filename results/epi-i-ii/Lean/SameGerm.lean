import EPIPaperICommonEllipticUniformGerm094
import EPIPaperICommonFastRankLabels093
import EPIPaperICommonEffectiveCriterion093
import EPIPaperICommonSymbolsLemma093
import EPIPaperICommonPropositionThreeTwo
import EPIPaperICommonTiltedJetLemma093
import EPIPaperIPropositionFourOne
import EPIPaperICommonNullPrimeLemma093

/-! The two tests on one marked germ, Paper I. Fix the simultaneous smoothing and both systems
of extension representatives before choosing any class, weights, contact orders, bound β or
subspace. The fast open set may still depend on that subspace. The slow estimate is uniform for
each allowed β and works for every nonsplit row. Both finite tests have the same slow curve,
rows and marking as the asymptotic test. -/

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
variable {K : Type u} [Field K]
variable {q p : ℕ}

open CentralJets Cusp Germ MarkedCharts

attribute [local instance 2100] Field.toCommRing
variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}

open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal

open EPI.ActualNormalConnecting
open BinaryFrame (OnDivisor Wspace LineFrame target obey along)
attribute [local instance] overClosed

variable {i : Function.Injective v} {C : Realized K (strict v fast)}
    {G : Realized K (strict v slow)} {X : Actual v fast f} {Y : Actual v slow s}
    [IsIntegral C.ideal.subscheme] [IsIntegral G.ideal.subscheme]


variable {g : C.group → Coker v fast} {l' : G.group → Coker v slow}
  (F : Readings i C G X s g) (S : Readings i G C Y f l')
  (R : C.rows) (N : G.rows)


/-- Local data for Paper I, Lemma 3.1. The higher coefficients of the two equations and of the
moving marks are free beyond the indicated orders. There is no choice of adapted chart, formal
inverse, lift of sections, or conclusion of a previous rank test among the hypotheses. Zero
leading classes are allowed. -/
structure InitialData (v : Ten → K × K) (f s : Bin K) (U : Coker v fast)
    (V : Coker v slow) (W : Variables → PowerSeries K) (q p : ℕ) : Prop where
  fastOrder : 0 < q
  slowOrder : 0 < p
  centre : centres (marksOf W) = v
  fastEquation : fibre K (fastOf W) = f
  slowEquation : fibre K (slowOf W) = s
  fastTruncated : truncated fast (marksOf W) (q-1) (fastOf W)
  slowTruncated : truncated slow (marksOf W) (p-1) (slowOf W)
  fastClass : leadingClass v fast q (marksOf W) (fstEq W) = U
  slowClass : leadingClass v slow p (marksOf W) (sndEq W) = V

/-- Compare at every level w ≥ max(qa,pb) and specialize to the first
common level. In particular the full codimension and divisibility
statements apply to any arc carrying the specified leading data. -/
theorem any_arc_3_1 [Infinite K] (cop : IsRelPrime f s)
    (h : InitialData v f s (g (C.cls R)) (l' (G.cls N)) W q p) :
    AllLevels F S R N W q p ∧
      ∀ (L : Type u) [Field L], AtFirstOrder F S R N W q p L := by
  have e : Function.Injective (centres (marksOf W)) := h.centre.symm ▸ i
  have all : AllLevels F S R N W q p := by
    refine ⟨e,fun D a c w d ha hc wf ws => ?_⟩
    refine compare_jets e i X Y cop h.centre h.fastEquation h.slowEquation
      h.fastTruncated h.slowTruncated (h.fastClass.trans (F.value _).symm)
      (h.slowClass.trans (S.value _).symm) d h.fastOrder h.slowOrder ha hc wf ws
      (F.bound R _ _ _ _ _ _) (S.bound N _ _ _ _ _ _) ?_
    exact fun _ t => ⟨F.top R t.1,S.top N t.2⟩
  exact ⟨all,fun L _ => all.first_order F S R N L h.fastOrder h.centre⟩

/-- All conclusions of the two-symbol lemma remain valid at *each* later
truncation. The bounds do not assert equality of the successive images. -/
theorem symbols_at_or_after_3_1 [Infinite K] (cop : IsRelPrime f s)
    (h : InitialData v f s (g (C.cls R)) (l' (G.cls N)) W q p) :
    ∃ e : Function.Injective (centres (marksOf W)),
      ∀ (D : Div) (a c w : ℕ), 0 ≤ D.1 → 0 < a → 0 < c → max (q*a) (p*c) ≤ w →
      ∀ (L : Type u) [Field L] (u₀ : Ten → L × L), EPI.Ten.VeryGeneral u₀ →
        let T := TwoWeights.remainder D a c
        TwoSymbols e i D T f s a c w
          (withDegree (commonResidual F S R N D T q p a c))
          (profileSize i C G D R q p a c (a-1))
          (profileSize i G C D N p q c a (c-1)) u₀ := by
  obtain ⟨e,t⟩ := (any_arc_3_1 F S R N cop h).1
  refine ⟨e,fun D a c w d ha hc hw L _ u₀ gen => ?_⟩
  obtain ⟨b,r⟩ := max_le_iff.mp hw
  exact (t D a c w d ha hc b r).two_symbols X Y h.centre d rfl
    (lt_of_lt_of_le (Nat.mul_pos h.fastOrder ha) b) gen

end
end EPI.Incidence.Coble.TwoWeights.Disk

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees EPI.PolynomialJet
open EPI.Mixed EPI.Mixed.Effective EPI.Directional
open EPI.Elliptic EPI.Elliptic.MarkedCubic
open SmoothingWithArcs Cusp FastCurve AlgebraicGerm
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open Filter Module BiranII BinaryFrame Disk Branch CentralJets
open EPI.FastChain.AddPoint EPI.FastChain.Pole EPI.MovingZero
open Copies BlowCenter BlowBase LocalDisk RelativeCurve Bridge EPI.Incidence.Coble.Normal
open ProjectiveMarks Smoothing FiberEquation Hartogs ActualSecondGeometry
open CenterMeet FastContacts MarkedSlice IntegralSpecialization
open EPI.ActualNormalConnecting IsLocalRing ValuedArc
attribute [local instance] Hartogs.over overClosed baseLaurent geometricAlgebraic
attribute [local instance 2100] Field.toCommRing
universe u

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {Q : Fin 2 → Geometric K} {y : Input → PowerSeries K} {μ : Geometric K}
variable {V : Cover T (μ • s)} {W : Ten → Fin 2 → PowerSeries K}

/-- The entire order of quantifiers on the fast curve.
The moving pole uses the same last quotient as the subspace test. -/
def FastAt094 (A : MarkedRows v f s) (D : Div) (P : Powers) (z : ℚ) : Prop :=
    (∀ L : Submodule (Geometric K) (A.fastH D P),
      GeneralRows (Geometric K) (conormalBundle A.C.cartier) (fun R => A.transverse R L z)) ∧
    (let _ := A.integralF
     onCurveOpen (Geometric K) fun q => q (closedPoint (Geometric K)) ∉ A.markAtThree.support ∧
      ∃ u : q.ker.IsEffectiveCartier,
      GeneralRows (Geometric K) (conormalBundle A.C.cartier) (fun R =>
        MovingRow (Geometric K) (conormalBundle A.C.cartier) (A.markAtThree^3) q R ∧
        A.fastPrevious R D P z = 0 ∧
        (finrank (Geometric K) (A.withPoint R u D P z):ℤ) = P.a-jetLoss D P z ∧
        A.generalPointTest R u D P z))

def FastTests094 (A : MarkedRows v f s) : Prop :=
  ∀ (D : Div) (P : Powers) (z : ℚ), Nonnegative D →
    2 ≤ P.a → 2 ≤ P.b → 2 ∣ P.a → EPI.Mixed.Window D P z →
    4 ∣ Slots.long ((oldClass D).2 ∘ Slots.positions) →
    FastAt094 A D P z

/-- Once two short slots have been prescribed we can place all the other
labels, before choosing the jet orders. The same relabeling serves both
the fast test and the moving pole, without changing the loss. -/
def AnyShortPair094 (A : MarkedRows v f s) : Prop :=
  ∀ (D : Div), Nonnegative D → ∀ j k : Ten, j ≠ 0 → k ≠ 0 → k ≠ j →
    ∃ σ : Equiv.Perm Ten, σ 0 = 0 ∧ σ (Slots.positions 8) = j ∧ σ (Slots.positions 9) = k ∧
      4 ∣ Slots.long ((oldClass (relabeled D σ)).2 ∘ Slots.positions) ∧
      ∀ (P : Powers) (z : ℚ), 2 ≤ P.a → 2 ≤ P.b → 2 ∣ P.a → EPI.Mixed.Window D P z →
        jetLoss (relabeled D σ) P z = jetLoss D P z ∧ FastAt094 A (relabeled D σ) P z

omit [CharZero K] [IsAlgClosed K] in
theorem fast_any_short_pair094 {A : MarkedRows v f s} (t : FastTests094 A) :
    AnyShortPair094 A := by
  intro D hd j k hj hk ne
  obtain ⟨σ,d,a,b,h⟩ := original_slots D hj hk ne
  refine ⟨σ,d,a,b,h,?_⟩
  intro P z p r q w
  obtain ⟨w₁,i⟩ := preserve_window σ d w
  have m : Nonnegative (relabeled D σ) := ⟨hd.1,fun j => hd.2 (σ j)⟩
  exact ⟨i,t _ P z m p r q w₁ h⟩

/-- Both choices of effective bounds on the same slow curve. -/
def FiniteTests094 (A : MarkedRows v f s) : Prop :=
  ∀ d m : ℕ, EqualRay.EffectiveCriterion A d m 17000 99 ∧
    EqualRay.EffectiveCriterion A d m 1000000 4999

/-- One pair of readings is used both in the arc comparison and for the ranks. -/
def CommonTests094 (A : MarkedRows v f s) : Prop :=
  let _ := A.integralF
  let _ := A.integralS
  (∀ (L : Type u) [Field L], Disk.PrescribedSymbols A.F A.S L) ∧
    (∀ R N W q p, Disk.InitialData v f s (A.g (A.C.cls R)) (A.l (A.G.cls N)) W q p →
      Disk.AllLevels A.F A.S R N W q p ∧
        ∀ (L : Type u) [Field L], Disk.AtFirstOrder A.F A.S R N W q p L) ∧
    Disk.LinkedComparison A.F ∧
    A.ellipticStatement094 ∧ FastTests094 A ∧ AnyShortPair094 A ∧ FiniteTests094 A

/-- This version works for any chosen presentation on the given full pair. -/
theorem common_tests094 (H : LocalModel e v f s Q T)
    (n : μ ≠ 0) (c : Classified V Q y W) (h : FullPair (s:=s) (μ:=μ) Q V W)
    (A : MarkedRows v f s) : CommonTests094 A := by
  let _ := A.integralF
  let _ := A.integralS
  obtain ⟨N,u,_⟩ := A.rigid_slow (SmoothingWithArcs.on_smoothing H)
  have fast : FastTests094 A := by
    intro D P z hd a b ev w j
    exact ⟨MarkedRows.proposition_6_1 H n c h hd a b ev w j,
      MarkedRows.lemma_8_1 (A:=A) n c h hd a b ev w j⟩
  refine ⟨fun L _ => Disk.prescribed_symbols A.F A.S L A.prescribed,
    fun R N _ _ _ => Disk.any_arc_3_1 A.F A.S R N
      (H.fast_prime.irreducible.isRelPrime_iff_not_dvd.mpr H.separate.1),
    Disk.proposition_3_2 A.F A.S A.prescribed H.separate.1 H.separate.2,
    A.elliptic_statement094 ⟨N,u⟩ ?_, fast, fast_any_short_pair094 fast, ?_⟩
  · exact fun D pos nx => (A.labelled_on_full_pair n h D pos nx).forget
  · intro d m
    exact ⟨EqualRay.proposition_10_1 h n d m (.inl ⟨rfl,rfl⟩),
      EqualRay.proposition_10_1 h n d m (.inr ⟨rfl,rfl⟩)⟩

/-- In particular the base, the smoothing, the mark and the curve readings
are chosen before all numerical parameters and all subspace tests. -/
def OneGerm094 (e : FieldOfDefinition →+* K) : Prop :=
  ∃ v f s Q T, LocalModel e v f s Q T ∧
    ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
      Classified V Q y W ∧ AlgebraicMarking e v y W ∧ FullPair (s:=s) (μ:=μ) Q V W ∧
      SurfaceTest v ∧
      (∀ (D : ℕ → Div) (m : ℕ → ℝ), Along atTop D m EPI.Tail.r (fun _ => 1) →
        ∃ (p : ℕ → Powers) (z : ℕ → ℚ), EPI.Mixed.Limits atTop D m p z ∧
          ∀ᶠ i in atTop, Ready v (D i) (p i) (z i)) ∧
      ∃ A : MarkedRows v f s, A.slowMatches ∧ A.fixedFast ∧ CommonTests094 A

theorem one_germ094 (e : FieldOfDefinition →+* K) : OneGerm094 e := by
  obtain ⟨v,f,s,Q,T,H,μ,n,V,y,W,c,t,h,A,_,slow,fast,_⟩ := central_marked_rows e
  exact ⟨v,f,s,Q,T,H,μ,n,V,y,W,c,t,h,on_surface H,
    fun _ _ => proposition_four_one H,A,slow,fast,common_tests094 H n c h A⟩

theorem complex_one_germ094 : OneGerm094 (Marked.embed ℂ) := one_germ094 _

end
end EPI.Incidence.Coble.TwoWeights.Applications

namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked EPI.Incidence.Coble.Normal Cusp
open EPIOneMarkedRees EPI.PolynomialJet EPI.Incidence.Image
open ProjectiveMarks BlowCenter Hartogs BlowBase Bridge
open LocalDisk MarkedSlice FastContacts
open TauCeti.AlgebraicGeometry (CodimensionOnePoint)
attribute [local instance] Hartogs.over
universe u

/-- On a future integral ray the real scalar is a positive integer.
Taking the first coordinate recovers the multiplier after primitivity
has given an integral representative. -/
theorem real_ray_integral094 {F B : Div} (p : Primitive F) (b : Future B) (q : ℝ)
    (d : (B.1 : ℝ) = q * F.1) (m : ∀ j, (B.2 j : ℝ) = q * F.2 j) :
    ∃ n : ℕ, 0 < n ∧ q = n ∧ B = n • F := by
  obtain ⟨z,h,e⟩ := p.coordinate b (real_null_multiple p.toNull d m)
  have zq : q = z := by
    have a : (0:ℝ) < F.1 := by exact_mod_cast p.degree
    apply mul_right_cancel₀ a.ne'
    rw [← d,e]
    change ((z * F.1 : ℤ) : ℝ) = _
    rw [Int.cast_mul]
  rw [← Int.toNat_of_nonneg h.le,natCast_zsmul] at e
  exact ⟨z.toNat,by omega,by rw [zq]; exact_mod_cast (Int.toNat_of_nonneg h.le).symm,e⟩

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {P : Fin 2 → Geometric K}
variable {T : FastContacts.Family e v f}

/-- Lemma 4.3 with a prime divisor and a real multiplier. Its sign is
forced by the positive degree of the projection. -/
theorem lemma_4_3_real (H : LocalModel e v f s P T)
    (x : CodimensionOnePoint (general v)) (q : ℝ) :
    let i := H.rigid.1.marks.inj (sites_injective e)
    let R := primeVector i x
    ((projection R).1 : ℝ) = q * ray.1 →
    (∀ j, ((projection R).2 j : ℝ) = q * ray.2 j) →
    (∃ n : ℕ, 0 < n ∧ q = n) ∧ Kdot R ≤ 0 := by
  intro i R d m
  have S := EPI.Mixed.on_surface H
  have c := codim_component i x
  obtain ⟨n,hn,eq,h⟩ := real_ray_integral094 Cusp.primitive (S.strict.component c) q d m
  exact ⟨⟨n,hn,eq⟩,S.exclude c h⟩

end
end EPI.Incidence.Coble.GeometricNef
