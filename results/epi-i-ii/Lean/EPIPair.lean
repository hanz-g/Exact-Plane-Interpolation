import EPIPaperIAlgebraicGermSmoothing
import EPIPaperIExpectedFromResiduals
import EPIPaperIDefectBound
import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty

/-! I.2.1. A single algebraic curve germ and the two strict transforms
in polynomial charts. The point and curve variables are shared throughout. -/
namespace EPI.I_II.Explicit.Smoothing
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
open EPI.Incidence EPI.Incidence.Coble
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image hiding pull
open EPI.Incidence.Coble.AlgebraicGerm EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.MarkedSmooth
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.MarkedSlice
open EPI.Leading EPI.PolynomialJet EPIOneMarkedRees MvPolynomial
attribute [local instance] RingHom.ker_isPrime

/-- A polynomial and its two kinds of charts on a blow-up. -/
def chartTests {K : Type} [Field K] (v : Ten → K × K) (a : Div) (f : R K) : Prop :=
  Prime f ∧ (f.totalDegree : ℤ) = a.1 ∧ (∀ i, ExactOrder (v i) f (ordersOf a i)) ∧
    (∀ P : Fin 3 → K, P ≠ 0 → ValuedArc.Singular P (ValuedArc.form a.1.toNat f) → MarkedPoint v P) ∧
    (∀ k i (w : Fin 2 → K), w 0 = 0 → ¬ ValuedArc.Singular w (PlaneBlowup.strict (v k) i (ordersOf a k) f))

/-- A unique transverse intersection off the exceptional lines and off infinity. -/
def onlyMeeting {K : Type} [Field K] (v : Ten → K × K) (f s : R K) (P : Fin 2 → K) : Prop :=
  MarkedMeet.Crossing v f s P ∧
  (∀ x : Fin 2 → K, (∀ i, x ≠ markCoordinate (v i)) → eval x f = 0 → eval x s = 0 → x = P) ∧
  (∀ x : Fin 2 → K, (∃ j, x j ≠ 0) → eval x (top 67 f) = 0 → eval x (top 6 s) ≠ 0) ∧
  ∀ (i : Ten) (x : Fin 2 → K), (∃ j, x j ≠ 0) →
    eval x (top (ordersOf fast i) (shift (v i) f)) = 0 →
    eval x (top (ordersOf slow i) (shift (v i) s)) ≠ 0

theorem only_of_single {K : Type} [Field K] {v : Ten → K × K} {f s : R K} {P : Fin 2 → K}
    (h : MarkedMeet.Single v fast slow f s P) : onlyMeeting v f s P := by
  refine ⟨h.cross,?_,?_,?_⟩
  · intro x o u w
    exact Spot.ordinary.inj (h.only (.ordinary x o) u w)
  · intro x n u w
    cases h.only (.infinity x n) u w
  · intro i x n u w
    cases h.only (.above i x n) u w

def central (A : Ten → Fin 3 → ℂ) (F : MvPolynomial (Fin 3) ℂ) : Prop :=
  F.IsHomogeneous 6 ∧ Prime F ∧ (∀ i, A i 0 ≠ 0) ∧
  (∀ i j, Parallel (A i) (A j) → i = j) ∧
  (∀ P : Fin 3 → ℂ, P ≠ 0 →
    ((eval P F = 0 ∧ ∀ j, eval P (pderiv j F) = 0) ↔ ∃ i, Parallel P (A i))) ∧
  ∀ i, ∃ L M : (Fin 3 → ℂ) →ₗ[ℂ] ℂ,
    L (A i) = 0 ∧ M (A i) = 0 ∧ Function.Surjective (L.prod M) ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∀ u, (onRay (A i) u F).coeff 2 = c * (L u * M u)

private theorem start (e : FieldOfDefinition →+* ℂ) : ∃ F, central (pointOn (point e)) F := by
  obtain ⟨F,h⟩ := sextic (opens e) (point_solves e)
  have y := h.nodal (opens e) (point_solves e)
  refine ⟨F,h.degree,y.integral,Coble.chart e,?_,?_,?_⟩
  · intro i j u
    rw [actual_node,actual_node] at u
    exact reordered.1 (y.distinct _ _ u)
  · intro P _
    rw [y.singular]
    constructor
    · rintro ⟨n,w⟩
      obtain ⟨i,hi⟩ := reordered.2 n
      exact ⟨i,by rw [actual_node,hi]; exact w⟩
    · rintro ⟨i,w⟩
      rw [actual_node] at w
      exact ⟨ordered i,w⟩
  · intro i
    have ne : pointOn (point e) i ≠ 0 :=
      fun h => Coble.chart e i (congrFun h 0)
    have z : OnMark (point e) (pointOn (point e) i) := by
      rw [actual_node]
      exact ⟨ordered i, fun _ _ => mul_comm ..⟩
    obtain ⟨_,L,M,g⟩ := (y.ordinary _ ne).mpr z
    exact ⟨L,M,g.radialA,g.radialB,g.independent,g.quadratic⟩

def frameTests {K : Type} [Field K] (v : Ten → K × K) : Prop :=
  ∀ τ : Fin 4 ↪ Ten, ∃ k : Ten × Fin 2,
    SmoothGerm (atMarks v) (frames v τ) 12 ∧
    SmoothGerm (atMarks v) (locus K fast ⊔ frames v τ) 2 ∧
    SmoothGerm (atMarks v) (locus K slow ⊔ frames v τ) 11 ∧
    SmoothGerm (atMarks v) (common v τ) 1 ∧
    SmoothGerm (atMarks v) (sectionTen v τ k) 10 ∧
    SmoothGerm (atMarks v) (common v τ ⊔ mark v k) 0

open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.SmoothingWithArcs EPI.Incidence.Coble.IntegralSpecialization
open EPIShared.ActualAtSitesMatrix BiranII

open EPIPaperI.ActualInitialWeightIdeals

/-- The reduction step for the top symbol, stated directly over the
power series ring to avoid packing the uniformizer into a structure. -/
theorem reduceTop {K : Type*} [Field K] {x g : coeffRing K} {q a : ℕ} (hq : 0 < q)
    (h : g ∈ initialWeightIdeal x (tau K) q (q*a+1)) :
    (fibre K x)^(a+1) ∣ fibre K g := by
  have k : a+1 ≤ TwoWeights.ceil (q*a+1) q := by
    by_contra! t
    have := (TwoWeights.ceil_le hq (q*a+1) a).mp (by omega)
    omega
  have hv : fibre K (tau K) = 0 := by simp [fibre,tau]
  obtain ⟨r,s,rfl,_⟩ := split_weight hq h
  apply (pow_dvd_pow _ k).trans
  exact ⟨fibre K r,by rw [map_add,map_mul,map_pow,map_mul,hv,zero_mul,add_zero]⟩

/-- I.3.1 in finite polynomials. The loss is the sum of the dimensions
of the two predecessor symbol spaces. The subspace in the intersection is
the image of the common residual space under multiplication by f^a s^c.
Here jetSpace n denotes sections modulo t^(n+1), so n = max(qa,pc)
is exactly the first simultaneous level of the lemma. -/
def initialForms {K : Type} [Field K] (v : Ten → K × K) (f s : R K) : Prop :=
  ∀ (W : Variables → PowerSeries K), reduceMarks PowerSeries.constantCoeff (marksOf W) = v →
    fibre K (fastOf W) = f → fibre K (slowOf W) = s →
    ∀ (q p : ℕ) (hq : 0 < q) (hp : 0 < p) (D : Div) (a c : ℕ),
    0 ≤ D.1 → 0 < a → 0 < c → ∀ n, max (q*a) (p*c) ≤ n →
      let b := marksOf W
      let T := D - (a • fast + c • slow)
      let U := residues D b n
      let L := linkedSpace D v W a c hq hp
      let L' := L.map (putBack v T f s a c)
      let loss := deficit D b (fastOf W) (slowOf W) q p a c
      Module.finrank K U ≤ Module.finrank K (U ⊓ L' : Submodule K (R K)) + loss ∧
      genericDim (ordersOf D) (D.1.toNat+1) ≤ Module.finrank K U ∧
      Module.finrank K U = Module.finrank K (jetSpace D b n) - Module.finrank K (jetSpace D b (n-1)) ∧
      Module.finrank K U ≤ Module.finrank K L + loss ∧
      (predecessorTests D W q p a c →
        ∀ g ∈ U, ∃! r : sections v T, r ∈ L ∧ g = f^a * s^c * r.val)

private theorem compareOnDisk {K : Type} [Field K] {v : Ten → K × K} {f s : R K}
    (X : Actual v fast f) (Y : Actual v slow s) (cop : IsRelPrime f s) :
    initialForms v f s := by
  intro W hv hx hy q p hq hp D a c d ha hc n bound
  subst f s
  obtain ⟨wf,ws⟩ := max_le_iff.mp bound
  cases n with
  | zero => exact (Nat.not_lt_zero _ ((Nat.mul_pos hq ha).trans_le wf)).elim
  | succ w =>
    refine ⟨exceptions d hv X Y cop hq hp ha hc rfl wf ws,lower_approx D _ _,
      (increment_eq ..).symm,?_,?_⟩
    · have u := (defect_bound d hv X Y cop hq hp ha hc rfl wf ws).2
      rw [increment_eq] at u
      exact u
    intro hs g hg
    have sec := residues_le_sections D (marksOf W) (w+1) hg
    obtain ⟨z,hz,e⟩ := (mem_residues _).mp hg
    obtain ⟨r,hr,l,t⟩ := finite_force X.nz Y.nz cop hq hp ha hc hs.1 hs.2 wf ws ⟨z,hz⟩
    have ge : g = (fibre K (fastOf W))^a * (fibre K (slowOf W))^c * r := e.symm.trans hr
    rw [hv,ge] at sec
    refine ⟨⟨r,section_cancel d X Y sec⟩,⟨⟨l,t⟩,ge⟩,?_⟩
    intro y hy
    apply Subtype.ext
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero a X.nz) (pow_ne_zero c Y.nz))
      (hy.2.symm.trans ge)

/-- The two-symbol estimate on every arc through the pair, and
arcs with two prescribed contacts, including the finite row tests. -/
def twoContacts {K : Type} [Field K] (v : Ten → K × K) (f s : R K) : Prop :=
  Coble.pair fast slow = 1 ∧
  (FastCurve.arithmeticGenus fast,Coble.norm fast,Kdot fast) = (2,-9,11) ∧
  (FastCurve.arithmeticGenus slow,Coble.norm slow,Kdot slow) = (1,-1,1) ∧
  initialForms v f s ∧
  ∀ (τ : Fin 4 ↪ Ten) (q p : ℕ) (hq : 0 < q) (hp : 0 < p)
      (F : Coker v fast) (G : Coker v slow),
    ∃ W : Variables → PowerSeries K,
      let b := marksOf W
      reduceMarks PowerSeries.constantCoeff b = v ∧
      (∀ j, b (τ j) = reduceMarks PowerSeries.C v (τ j)) ∧
      (universalJump fast).map (evaluateFamily b) = contactIdeal K q F ∧
      (universalJump slow).map (evaluateFamily b) = contactIdeal K p G ∧
      leadingClass v fast q b (fstEq W) = F ∧ leadingClass v slow p b (sndEq W) = G ∧
      fibre K (fastOf W) = f ∧ fibre K (slowOf W) = s ∧
      truncated fast b (q-1) (fastOf W) ∧ truncated slow b (p-1) (slowOf W) ∧
      ∀ (D T : Div) (a c : ℕ) (ef es : ℤ),
        0 ≤ D.1 → 0 < a → 0 < c → D - (a • fast + c • slow) = T →
        fast.1 ≤ T.1 → slow.1 ≤ T.1 →
        RowTests D T v W a c hq hp ef es (Coble.pair T slow) →
        ∀ w, max (q*a) (p*c) ≤ w+1 →
          let m := genericDim (ordersOf D) (D.1.toNat+1)
          m ≤ increment D b w ∧
          (increment D b w : ℤ) ≤ Target v T ef es (Coble.pair T slow) ∧
          (euler T - euler D = ef + es → Coble.pair T slow ≤ ef + es →
            ef + es ≤ Coble.pair T fast - 1 →
            (Module.finrank K (sections v (T-fast)) : ℤ) ≤ max 0 (euler (T-fast)) →
            (Module.finrank K (sections v (T-slow)) : ℤ) ≤ max 0 (euler (T-slow)) →
            m = tri (D.1.toNat+1) - jetLength (ordersOf D))

private theorem contacts {K : Type} [Field K] {v : Ten → K × K} {f s : R K}
    (o : OnOneSurface v f s) (X : Actual v fast f) (Y : Actual v slow s)
    (pr : Prime f) (sep : ¬ f ∣ s) : twoContacts v f s := by
  obtain ⟨i,t,u,_,_,all⟩ := o
  refine ⟨i,t,u,compareOnDisk X Y (pr.irreducible.isRelPrime_iff_not_dvd.mpr sep),?_⟩
  intro τ q p hq hp F G
  obtain ⟨H,k,M,hτ,hM,arcs⟩ := all τ
  obtain ⟨W,⟨h,_,a⟩,_⟩ := arcs q p hq hp F G
  have ht := h.2.1.2
  rw [hτ] at ht
  refine ⟨W,h.2.1.1,ht,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,
    a.1,a.2.1,a.2.2.1,a.2.2.2.1,?_⟩
  intro D T r c ef es d hr hc hT tf ts test w bound
  obtain ⟨lo,hi⟩ := finite_on_arc hM h X Y pr sep hq hp d hr hc hT tf ts test bound
  refine ⟨lo,hi,?_⟩
  intro e hs hf rf rs
  exact (upper_exact d ((Int.ofNat_le.mpr lo).trans (hi.trans (target_euler e hs hf rf rs)))).1

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.CurveEuler
open scoped AlgebraicGeometry

def firstDim {K : Type} [Field K] (Z : Scheme.{0}) (π : Z ⟶ Spec (.of K)) (M : Z.Modules)
    (g : ℕ) : Prop :=
  let _ : Z.Over (Spec (.of K)) := ⟨π⟩
  FiniteDimensional K (Cohomology M 1) ∧ Module.finrank K (Cohomology M 1) = g

open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.ProjCoordinates
open CategoryTheory.Limits

def curveData {K : Type} [Field K] {Y : Scheme.{0}} (b : Y ⟶ Plane K)
    (I : Y.IdealSheafData) (g : ℕ) : Prop :=
  let Z := I.subscheme
  let π := I.subschemeι ≫ b ≫ ProjectiveMarks.base K
  IsIntegral Z ∧ SmoothOfRelativeDimension 1 π ∧ IsProper π ∧
  firstDim Z π (_root_.SheafOfModules.free (R:=Z.ringCatSheaf) PUnit.{1}) g

/-- The blow-up is specified by its universal property. The two
strict transforms are schematic closures over the same open complement.
Their intersection is the spectrum of the geometric base field. -/
def surfacePair {K : Type} [Field K] (v : Ten → K × K) (f s : R K) (P : Fin 2 → K) : Prop :=
  let C := centre (coordsOf v)
  ∃ (Y : Scheme.{0}) (b : Y ⟶ Plane K),
    IsProper b ∧ SmoothOfRelativeDimension 2 (b ≫ ProjectiveMarks.base K) ∧
    (C.comap b).IsEffectiveCartier ∧
    (∀ (T : Scheme.{0}) (r : T ⟶ Plane K), (C.comap r).IsEffectiveCartier →
      ∃! u : T ⟶ Y, u ≫ b = r) ∧
    IsIso (b ∣_ C.support.compl) ∧
    ∃ (F S : (Plane K).IdealSheafData) (I J : Y.IdealSheafData),
      (∀ i : Fin 3, F.comap (inclusion K i) = Hypersurface.localIdeal (ValuedArc.form 67 f) i) ∧
      (∀ i : Fin 3, S.comap (inclusion K i) = Hypersurface.localIdeal (ValuedArc.form 6 s) i) ∧
      I = Saturation.close (F.comap b) (C.comap b).support.compl ∧
      J = Saturation.close (S.comap b) (C.comap b).support.compl ∧
      curveData b I 2 ∧ curveData b J 1 ∧
      ∃ t : Spec (.of K) ⟶ Y, IsClosedImmersion t ∧ t ≫ b = markedPoint P ∧
        t ≫ b ≫ ProjectiveMarks.base K = 𝟙 _ ∧ I ⊔ J = t.ker ∧
        ∃ w : Spec (.of K) ≅ pullback I.subschemeι J.subschemeι,
          w.hom ≫ pullback.fst _ _ ≫ I.subschemeι = t ∧
          w.hom ≫ pullback.snd _ _ ≫ J.subschemeι = t

private theorem ofPair {K : Type} [Field K] {v : Ten → K × K} {f s : R K} {P : Fin 2 → K}
    (i : Function.Injective v) (J : IntegralFiber.IntegralPair v f s)
    (u : Crossing.One v 67 f 6 s P) (t : SmoothFiber.SmoothProper v 67 f)
    (e : SmoothFiber.SmoothProper v 6 s)
    (df : HasGenus (curveMap v 67 f) 2) (ds : HasGenus (curveMap v 6 s) 1) :
    surfacePair v f s P := by
  have sep : Separated (coordsOf v) := by
    intro j k jk
    unfold Apart
    by_contra! h
    apply jk
    apply i
    apply Prod.ext
    · exact (sub_eq_zero.mp ((not_iff_not.mpr isUnit_iff_ne_zero).mp (h 0) |> not_not.mp)).symm
    · exact (sub_eq_zero.mp ((not_iff_not.mpr isUnit_iff_ne_zero).mp (h 1) |> not_not.mp)).symm
  obtain ⟨hf,bf⟩ := df
  obtain ⟨hs,bs⟩ := ds
  let C := centre (coordsOf v)
  exact ⟨_,down (coordsOf v),proper_down _,RadialChart.surface_smooth sep,
    C.isEffectiveCartier_comap_blowupToBase,
    fun _ _ h => C.existsUnique_comp_blowupToBase_eq_of_isEffectiveCartier h,iso_outside _,
    FiberEquation.member 67 f,FiberEquation.member 6 s,FiberEquation.curve v 67 f,
    FiberEquation.curve v 6 s,Hypersurface.restrict _,Hypersurface.restrict _,
    StrictCurve.closure ..,StrictCurve.closure ..,
    ⟨J.1,t.1,t.2,hf,bf⟩,⟨J.2,e.1,e.2,hs,bs⟩,u⟩

/-- Coordinates over one smooth algebraic germ. Each equation is tested on
the very same geometric fiber over its Laurent series parameter. -/
theorem partI_pair :
    ∃ (A : Ten → Fin 3 → ℂ) (F : MvPolynomial (Fin 3) ℂ), central A F ∧
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (ρ : B →+* ℂ)
      (σ : Local ρ →+* PowerSeries ℂ) (Z : Ten → Fin 2 → Local ρ),
      Algebra.FiniteType ℂ B ∧ (∀ c : ℂ, ρ (algebraMap ℂ B c) = c) ∧
      (∀ c : ℂ, σ (algebraMap B (Local ρ) (algebraMap ℂ B c)) = PowerSeries.C c) ∧
      (∃ t : Local ρ, σ t = PowerSeries.X ∧ IsLocalRing.maximalIdeal (Local ρ) = Ideal.span {t}) ∧
      Algebra.IsSmoothAt ℂ (RingHom.ker ρ) ∧ IsRegularLocalRing (Local ρ) ∧
      ringKrullDim (Local ρ) = 1 ∧ IsDomain (Local ρ) ∧ Function.Injective σ ∧
      (∀ i j, PowerSeries.constantCoeff (σ (Z i j)) = A i j.succ / A i 0) ∧
      ∃ (v : Ten → Geometric ℂ × Geometric ℂ) (f s : R (Geometric ℂ)) (P : Fin 2 → Geometric ℂ),
        (∀ i j, genericMap ℂ (σ (Z i j)) = markCoordinate (v i) j) ∧
        Function.Injective v ∧ Transverse.general v ∧
        chartTests v fast f ∧ chartTests v slow s ∧ onlyMeeting v f s P ∧
        surfacePair v f s P ∧
        h0 v fast = 1 ∧ h0 v slow = 1 ∧
        Module.finrank (Geometric ℂ) (Coker v fast) = 10 ∧
        Module.finrank (Geometric ℂ) (Coker v slow) = 1 ∧
        MarkedSmooth.Meets v f s ∧ frameTests v ∧ twoContacts v f s := by
  obtain ⟨F,hF⟩ := start (Marked.embed ℂ)
  obtain ⟨v,f,s,P,T,H,μ,_,V,y,W,c,b,Q⟩ := complex_smoothing
  obtain ⟨x,ι,fi,G,_,ρ,σ,_,_,_,_,_,_,a,_,_,m,_⟩ := b
  obtain ⟨_,_,_,_,_,_,_,_,_,J,U,Z,df,ds,N,_,M,_⟩ := Q
  have ha := H.fast_smooth
  have hb := H.smooth
  have u := M.tests.data.deforms
  refine ⟨_,F,hF,_,_,_,ρ,σ,familyAt ρ,?_,?_,?_,?_,a.smooth,a.regular,a.dimension,a.domain,
    a.injective,?_,v,f,s,P,?_,N.separated,u.frame,⟨H.fast_prime,ha.actual.degree,
    ha.actual.order,ha.plane,ha.exceptional⟩,⟨H.slow_prime,hb.actual.degree,hb.actual.order,
    hb.plane,hb.exceptional⟩,only_of_single H.single,
    ofPair N.separated J U Z.fast Z.slow df ds,H.rigid.2.1,H.rigid.2.2.1,
    H.rigid.2.2.2.1,H.rigid.2.2.2.2,u.meet,?_,contacts (on_smoothing H) ha.actual hb.actual H.fast_prime H.separate.1⟩
  · infer_instance
  · intro z
    change ρ (toRing G x (MvPolynomial.C z)) = z
    rw [a.point]
    simp [AlgebraicGerm.center,put]
  · intro z
    change σ (germ ρ (MvPolynomial.C z)) = _
    rw [a.expansion]
    simp [put]
  · exact ⟨_,(a.expansion _).trans (put_base ..),a.parameter⟩
  · intro i j
    have eq : σ (familyAt ρ i j) = W i j := congrFun (congrFun m.marks i) j
    rw [eq]
    have ht := congrFun (c.toMarkChanges.marks i).1 j
    fin_cases j <;> exact ht
  · intro i j
    have eq : σ (familyAt ρ i j) = W i j := congrFun (congrFun m.marks i) j
    rw [eq]
    exact congrFun (c.toMarkChanges.marks i).2 j
  · intro τ
    obtain ⟨k,d⟩ := M.tests.frames τ
    exact ⟨k,d.ambient,d.swift,d.gentle,d.curve,d.slice,d.point⟩

end
end EPI.I_II.Explicit.Smoothing
