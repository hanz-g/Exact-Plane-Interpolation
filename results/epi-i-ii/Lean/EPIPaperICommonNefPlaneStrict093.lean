import EPIPaperICommonNefPlaneCriterion093
import EPIPaperICommonNefSupportingZero
import EPIPaperICommonNefSingleRay
import EPIPaperIParallelMultiples
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.GenericPoint

/-! I, 9.2. Strictness from a supporting hyperplane and effective multiples. -/

namespace EPI.Incidence.Coble.GeometricNef.Points
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
open Filter Topology
open EPI.Directional EPI.Quartet.Asymptotic BiranII
open scoped Classical
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

section
/-! I, 9.2. Signed supporting classes on a positive spherical open set. -/
variable {ι : Type*} [Fintype ι] {w y : ι → ℝ} {U : Set (ι → ℝ)}

/-- Translate the functional in its contact direction. No sign
assumption on the degree or the exceptional coordinates is needed. -/
theorem signed_support (h : sphereOpen U) (a : w ∈ U) {D : ℝ}
    (e : ∑ j, w j * y j = D) (f : ∀ x ∈ U, (∑ j, x j * y j) ≤ D) :
    y = D • w := by
  have add (x : ι → ℝ) :
      ∑ j, x j * (y + |D| • w) j = ∑ j, x j * y j + |D| * ∑ j, x j * w j := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have t : y + |D| • w = (D+|D|) • w := by
    apply supporting_nonnegative h a (by linarith [neg_le_abs D])
    · rw [add,e]
      simp only [← sq,← BiranII.radius_sq,(h.1 a).2,one_pow,mul_one]
    intro x l
    rw [add]
    exact add_le_add (f x l)
      (mul_le_of_le_one_right (abs_nonneg D) (unit_scalar (h.1 l).2 (h.1 a).2))
  rw [add_smul] at t
  exact add_right_cancel t
end

section
/-! I, 9.2. Actual integral Cartier curves have positive ample degree and effective powers. -/
variable [X.IsProjectiveOver K] [IsIntegral X] {I : X.IdealSheafData}

theorem effective_pow (dim : topologicalKrullDim X ≤ 2) (c : I.IsEffectiveCartier) (k : ℕ) :
    0 < betti K (divisor c ^ k) 0 := by
  induction k with
  | zero =>
    rw [pow_zero]
    have h := sections_of_generated K (InvertibleSheaf.trivial X)
      (InvertibleSheaf.isGloballyGenerated_trivial X)
    rwa [LineBundleClass.mk_trivial] at h
  | succ n ih =>
    have q := (subtract K dim c (divisor c ^ (n+1))).1
    rw [pow_succ,mul_assoc,show divisor c * mk c.toInvertibleSheaf = 1 from inv_mul_cancel _,
      mul_one] at q
    rw [pow_succ]
    exact ih.trans_le q

theorem curve_positive (dim : topologicalKrullDim X = 2) [IsIntegral I.subscheme]
    (c : I.IsEffectiveCartier) {A : LineBundleClass X} (h : A.IsAmple) :
    0 < cross K (divisor c) A := by
  have : AlgebraicGeometry.IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have d : topologicalKrullDim I.subscheme = 1 := by
    have p := (coheight_eq_one_iff_mem_pointsOfDimension K (n:=2)
      (X:=X) (by exact_mod_cast dim)).mp c.coheight_subschemeι_genericPoint
    rw [← I.vanishingIdeal_closure_subschemeι_genericPoint]
    exact topologicalKrullDim_subscheme_vanishingIdeal_closure_of_mem_pointsOfDimension p
  exact Int.cast_pos.mpr
    (classIntersectionNumber_inv_mk_toInvertibleSheaf_pos_of_isAmple K c d h)
end

section
/-! I, 9.2. Recover the whole integral class from contact, and its degree from any ample class. -/
variable {K} {ι : Type*} [Fintype ι] (Y : PlaneData K ι X) {w : ι → ℝ}
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X = 2)
include dim
variable {U : Set (ι → ℝ)}

theorem contact_coordinates (h : ExactCone K (marksOf Y) U) (a : w ∈ U)
    {I : X.IdealSheafData} (c : I.IsEffectiveCartier)
    {d : ℤ} {b : ι → ℤ} (z : signedClass Y d b = divisor c)
    (p : realTest K (axes Y) (weights w) (divisor c) = 0) :
    (fun i => (b i:ℝ)) = (d:ℝ) • w := by
  apply signed_support h.1 a
  · rw [← z, test_signed Y w dim.le] at p
    exact (sub_eq_zero.mp p).symm
  intro x hx
  have l := cone_closure Y dim h (subset_closure hx) I c
  rw [← test_eq_along, ← z, test_signed Y x dim.le] at l
  exact sub_nonneg.mp l

theorem contact_degree {A : LineBundleClass X} (ha : A.IsAmple) (q : ∑ i, w i^2 = 1)
    {d : ℤ} {b : ι → ℤ} (r : (fun i => (b i:ℝ)) = (d:ℝ) • w)
    (p : 0 < cross K (signedClass Y d b) A) : 0 < d := by
  have t := positive_test Y dim w q ha
  obtain ⟨e,f,rfl⟩ := signed_surj Y A
  rw [test_signed Y w dim.le] at t
  rw [pairing_real Y dim.le] at p
  have m : ∀ i, (b i:ℝ) = d * w i := fun i => congrFun r i
  simp only [m,mul_assoc,← Finset.mul_sum,← mul_sub] at p
  exact Int.cast_pos.mp (pos_of_mul_pos_left p t.le)
end

section
/-! I, 9.2. Empty large parallel multiples exclude integral contact. -/
variable {K} {ι : Type*} [Fintype ι] (Y : PlaneData K ι X)
variable {w : ι → ℝ} {U : Set (ι → ℝ)}

theorem class_of_multiple (d : ℕ) (b : ι → ℕ) (k : ℕ) :
    system (marksOf Y) (k*d) (fun i => k*b i) = (system (marksOf Y) d b)^k := by
  induction k with
  | zero =>
    have e : (fun i => 0*b i) = 0 := by ext; simp
    rw [e,zero_mul,empty_coordinates,pow_zero]
  | succ k ih =>
    have e : (fun i => (k+1)*b i) = (fun i => k*b i) + b := by
      ext i
      simp only [Pi.add_apply,add_mul,one_mul]
    rw [e,add_mul,one_mul,add_system,ih,pow_succ]

theorem empty_multiple (h : ExactCone K (marksOf Y) U) (a : w ∈ U)
    (s : 3 < ∑ i, w i) {d : ℕ} {b : ι → ℕ}
    (t : 0 < d) (r : realOrders b = (d:ℝ) • w) :
    ∃ k : ℕ, 2 ≤ k ∧ betti K ((system (marksOf Y) d b)^k) 0 = 0 := by
  obtain ⟨M,p⟩ := h.2 {w} isCompact_singleton (Set.singleton_subset_iff.mpr a)
  obtain ⟨k,l,u,g,e⟩ := ray_multiple (h.1.1 a) t r M
  refine ⟨k,l,?_⟩
  have f := p _ u g (Set.mem_singleton_iff.mpr e) (k*d)
  obtain ⟨b₁,b₂⟩ := parallel_arithmetic (h.1.1 a).2 s t r
  have z := null_expected b₁ b₂ l
  rw [class_of_multiple, expected] at f
  omega

theorem unsigned_contact {d : ℤ} {b : ι → ℤ} (a : ∀ i, 0 < w i)
    (p : 0 < d) (r : (fun i => (b i:ℝ)) = (d:ℝ) • w) :
    ∃ (e : ℕ) (f : ι → ℕ), 0 < e ∧ realOrders f = (e:ℝ) • w ∧
      system (marksOf Y) e f = signedClass Y d b := by
  have z (i : ι) : 0 ≤ b i := by
    have t : (b i:ℝ) = d * w i := congrFun r i
    have hd : (0:ℝ) < d := by exact_mod_cast p
    have hb : (0:ℝ) < b i := t.symm ▸ mul_pos hd (a i)
    exact_mod_cast hb.le
  refine ⟨d.toNat,fun i => (b i).toNat,by omega,?_,?_⟩
  · funext i
    change ((b i).toNat:ℝ) = (d.toNat:ℝ)*w i
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (z i),← Int.cast_natCast,Int.toNat_of_nonneg p.le]
    exact congrFun r i
  · rw [system_eq,Int.toNat_of_nonneg p.le]
    simp only [Int.toNat_of_nonneg (z _)]
end

section
/-! I, 9.2. Strict nefness above canonical slope three in the interior. -/
variable {K} {ι : Type*} [Fintype ι] (Y : PlaneData K ι X) {w : ι → ℝ}
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X = 2)
include dim
variable {U : Set (ι → ℝ)}

theorem strict_interior (h : ExactCone K (marksOf Y) U) (a : w ∈ U)
    (s : 3 < ∑ i, w i) (I : X.IdealSheafData) [IsIntegral I.subscheme]
    (c : I.IsEffectiveCartier) : 0 < along K (marksOf Y) (divisor c) w := by
  have t := cone_closure Y dim h (subset_closure a) I c
  apply lt_of_le_of_ne t
  intro bad
  rw [← test_eq_along] at bad
  obtain ⟨d,b,z⟩ := signed_surj Y (divisor c)
  have r := contact_coordinates Y dim h a c z bad.symm
  obtain ⟨A,hA⟩ := Scheme.IsProjectiveOver.exists_isAmple K X
  have p := curve_positive K dim c hA
  rw [← z] at p
  have g := h.1.1 a
  have pd := contact_degree Y dim hA ((sphere_equiv w).mp g.2) r p
  obtain ⟨e,f,pe,x,y⟩ := unsigned_contact Y g.1 pd r
  obtain ⟨k,_,l⟩ := empty_multiple Y h a s pe x
  rw [y,z] at l
  exact (effective_pow K dim.le c k).ne l.symm
end

end
end EPI.Incidence.Coble.GeometricNef.Points
