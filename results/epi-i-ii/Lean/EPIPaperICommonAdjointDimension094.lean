import EPIPaperICommonAdjointSmallDivisor094

/-! II 10.2 and 10.4. Duality and the dimension excess on a rational surface. -/

namespace EPI.Incidence.Adjoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open EPI.Incidence.SurfaceTrace

section
/-! Paper II, Lemmas 10.2 and 10.4. Euler symmetry and a trace on the chosen class. -/
open Filter
variable [X.IsProjectiveOver K] [IsIntegral X] [IsAlgClosed K]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {W : LineBundleClass X} (P : Polarization K W)

/-- Euler data of the marked surface. The second equality follows
from the intersection formula for the canonical class. -/
structure EulerData (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (C : LineBundleClass Y) : Prop where
  unit : betti k (1 : LineBundleClass Y) 1 = 0
  one : euler k (1 : LineBundleClass Y) = 1
  symm : ∀ L, euler k L⁻¹ = euler k (C * L)

variable (R : EulerData K W) {H : LineBundleClass X} (ha : H.IsAmple)
include d P R ha

theorem asymptotic_zero :
    ∀ᶠ n : ℕ in atTop, betti K (H^n)⁻¹ 0 = 0 ∧ betti K (H^n)⁻¹ 1 = 0 := by
  obtain ⟨L,rfl⟩ := mk_surjective H
  obtain ⟨N,hN⟩ := L.exists_isGloballyGenerated_tensorPow ha
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
  have a := ha.pow hp
  refine ⟨inverse_empty d a,effective_inverse d P R.unit _ ?_
    (fun _ e => classIntersectionNumber_nonneg_of_mem_effectiveClasses K d e a)
      (classIntersectionNumber_pos_of_isAmple K d a a)⟩
  rw [← LineBundleClass.mk_tensorPow]
  exact effective_of_sections K (sections_of_generated K _ (hN n hn))

theorem asymptotic_rank :
    ∀ᶠ n : ℕ in atTop, betti K (H^n)⁻¹ 2 = betti K (W * H^n) 0 := by
  filter_upwards [asymptotic_zero d P R ha,positive_serre (K:=K) ha W] with n q r
  have m := R.symm (H^n)
  rw [surface_euler,surface_euler,q.1,q.2,r 1 (by decide),r 2 (by decide)] at m
  omega

omit d ha [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] [IsAlgClosed K] in
theorem trace_exists (L : InvertibleSheaf X) (e : mk L = W) :
    ∃ t : Module.Dual K (Cohomology L.obj 2), t ≠ 0 := by
  have p := upper_of_empty K (degree_negative_empty P W P.negative)
  have h := R.symm 1
  rw [inv_one, R.one,mul_one] at h
  rw [← h,← e,betti_mk] at p
  obtain ⟨v,hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R:=K)
    (M:=Cohomology L.obj 2)).mp (by omega)
  obtain ⟨t,ht⟩ := Module.Projective.exists_dual_ne_zero K hv
  exact ⟨t,fun z => ht (by rw [z];rfl)⟩
end

section
/-! Paper II, Lemmas 10.2 and 10.4. Top and middle duality on both types of surface. -/
open Filter
variable [X.IsProjectiveOver K] [IsIntegral X] [IsAlgClosed K]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {W : LineBundleClass X} (P : Polarization K W)
  (R : EulerData K W)
include d P R

theorem trace_lines (C : InvertibleSheaf X) (h : mk C = W)
    {t : Module.Dual K (Cohomology C.obj 2)} (ht : t ≠ 0) (A : InvertibleSheaf X) :
    Function.Bijective (pairing t A.obj) := by
  refine ⟨injective_pair d.le ht A.obj,?_⟩
  have : AlgebraicGeometry.IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
  obtain ⟨H,a⟩ := Scheme.IsProjectiveOver.exists_isAmple K X
  obtain ⟨N,r⟩ := A.obj.exists_epi_biproduct_of_isAmple H a
  obtain ⟨n,q,l⟩ := ((asymptotic_rank d P R a).and (eventually_ge_atTop N)).exists
  obtain ⟨L,e⟩ := mk_surjective ((mk H ^ n)⁻¹)
  obtain ⟨k,p,hp⟩ := r n l L e
  have m : betti K (mk L) 2 = betti K (mk C * (mk L)⁻¹) 0 := by
    rw [h,e,inv_inv,q]
  exact represent_quotient d.le ht p (represent_sum L (bijective_lines d.le ht L m).2 k)

theorem top_rank (A : LineBundleClass X) :
    betti K A 2 = betti K (W * A⁻¹) 0 := by
  obtain ⟨L,rfl⟩ := mk_surjective A
  obtain ⟨C,h⟩ := mk_surjective W
  obtain ⟨t,ht⟩ := trace_exists P R C h
  have q : Function.Bijective (linePair t L) := by
    have e := trace_lines d P R C h ht L
    rw [show ⇑(linePair t L) =
        (pairing t L.obj) ∘ (L.cohomologyZeroTensorDualEquivHom C.obj) from
      funext (linePair_eq t L)]
    exact e.comp (L.cohomologyZeroTensorDualEquivHom C.obj).bijective
  have s := (LinearEquiv.ofBijective _ q).finrank_eq
  have e := (cohomologyBaseLinearEquivOfIso K (C.tensorProductObjIso L.dual) 0).finrank_eq
  rw [← h,LineBundleClass.inv_mk,← LineBundleClass.mk_tensorProduct,betti_mk,betti_mk,e,s]
  unfold Module.Dual
  rw [Module.finrank_linearMap K K,Module.finrank_self,mul_one]

theorem middle_rank (A : LineBundleClass X) :
    betti K A⁻¹ 1 = betti K (W * A) 1 := by
  have q := R.symm A
  rw [surface_euler,surface_euler,top_rank d P R A⁻¹,
    top_rank d P R (W * A),inv_inv,mul_inv,
    ← mul_assoc,mul_inv_cancel,one_mul] at q
  omega
end

section
/-! Paper II, Lemmas 10.2 and 10.4. The dimension inequality in the non-effective case. -/
open Filter
variable [X.IsProjectiveOver K] [IsIntegral X] [IsAlgClosed K]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {W : LineBundleClass X} (P : Polarization K W)
  (R : EulerData K W)

include d R in
omit [IsAlgClosed K] in
theorem euler_sum (B : LineBundleClass X) :
    euler K B + euler K B⁻¹ = 2 + classIntersectionNumber K X B B := by
  have q := classIntersectionNumber_eq (k:=K) B B⁻¹
  rw [classIntersectionNumber_inv_right K d.le,inv_inv,inv_mul_cancel] at q
  change -classIntersectionNumber K X B B =
    euler K 1 - euler K B⁻¹ - euler K B + euler K (1 : LineBundleClass X) at q
  rw [R.one] at q
  omega

include d P R

theorem unit_canonical : betti K W 1 = 0 := by
  have m := middle_rank d P R 1
  rwa [inv_one,mul_one,R.unit,eq_comm] at m

/-- With no sections of B, there are more sections of the adjoint
than obstructions to lifting them through a rank two extension.
Only Euler symmetry and the square of B enter the calculation. -/
theorem adjoint_excess (B : LineBundleClass X) (empty : betti K B 0 = 0)
    (pos : 0 < P.deg (Additive.ofMul B)) (big : 0 < classIntersectionNumber K X B B) :
    betti K (W * B⁻¹) 1 < betti K (W * B) 0 := by
  have f : betti K (W * B⁻¹) 0 = 0 := by
    apply degree_negative_empty P
    change P.deg (Additive.ofMul W - Additive.ofMul B) < 0
    rw [map_sub]
    exact sub_neg.mpr (P.negative.trans pos)
  have g : betti K B⁻¹ 0 = 0 := by
    apply degree_negative_empty P
    change P.deg (-Additive.ofMul B) < 0
    rw [map_neg]
    exact neg_neg_of_pos pos
  have x := middle_rank d P R B⁻¹
  rw [inv_inv] at x
  have e := euler_sum d R B
  rw [surface_euler,surface_euler,top_rank d P R B,top_rank d P R B⁻¹,
    inv_inv,empty,g,f,x] at e
  omega
end

end
end EPI.Incidence.Adjoint
