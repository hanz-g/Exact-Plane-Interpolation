import EPIPaperICommonTraceAdjoint094

/-! II 10.2 and 10.4. A strict inequality for small divisors and the effective case. -/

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
/-! Paper II, Lemmas 10.2 and 10.4. A degree test for a surface with negative canonical degree. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X ≤ 2)

/-- A degree strictly positive on nonzero effective classes, negative
on the canonical class, with negative semidefinite kernel. -/
structure Polarization (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsIntegral Y]
    (W : LineBundleClass Y) where
  deg : Additive (LineBundleClass Y) →+ ℤ
  pos : ∀ a, a ∈ Y.effectiveClasses → a ≠ 0 → 0 < deg a
  nonpos : ∀ a, deg a = 0 → meet k a a ≤ 0
  negative : deg (Additive.ofMul W) < 0

include dim
theorem meet_plus (a b c : Additive (LineBundleClass X)) :
    meet K a (b+c) = meet K a b + meet K a c :=
  classIntersectionNumber_mul_right K dim _ _ _

theorem meet_minus (a b c : Additive (LineBundleClass X)) :
    meet K (a-b) c = meet K a c - meet K b c := by
  change classIntersectionNumber K X (a.toMul * b.toMul⁻¹) c.toMul = _
  rw [classIntersectionNumber_mul_left K dim,classIntersectionNumber_inv_left K dim]
  exact (sub_eq_add_neg _ _).symm

theorem meet_sub (a b c : Additive (LineBundleClass X)) :
    meet K a (b-c) = meet K a b - meet K a c := by
  rw [meet_comm (K:=K) a,meet_minus (K:=K) dim,meet_comm (K:=K) b,meet_comm (K:=K) c]

theorem meet_zsmul (n : ℤ) (a b : Additive (LineBundleClass X)) :
    meet K (n • a) b = n * meet K a b := by
  let f : Additive (LineBundleClass X) →+ ℤ :=
    AddMonoidHom.mk' (fun c => meet K c b) (fun x y =>
      classIntersectionNumber_mul_left K dim _ _ _)
  exact (map_zsmul f n a).trans (smul_eq_mul _ _)

theorem meet_zsmul_right (n : ℤ) (a b : Additive (LineBundleClass X)) :
    meet K a (n • b) = n * meet K a b := by
  rw [meet_comm (K:=K) a,meet_zsmul (K:=K) dim,meet_comm (K:=K) b]
end

section
/-! Paper II, Lemmas 10.2 and 10.4. A strict intersection estimate below half the degree. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X ≤ 2)
  {W : LineBundleClass X} (P : Polarization K W)
include dim P

theorem cross_pos {a b : Additive (LineBundleClass X)}
    (x : 0 < P.deg a) (y : 0 ≤ P.deg b) (u : 0 ≤ meet K a a)
    (v : 0 < meet K b b) : 0 < meet K a b := by
  by_contra! h
  have w := P.nonpos (P.deg a • b - P.deg b • a) (by rw [map_sub,map_zsmul,map_zsmul,
    smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
  simp only [meet_minus (K:=K) dim,meet_sub (K:=K) dim,meet_zsmul (K:=K) dim,
    meet_zsmul_right (K:=K) dim,meet_comm (K:=K) b a] at w
  have t := mul_pos x (mul_pos x v)
  have k := mul_nonneg y (mul_nonneg y u)
  have l := mul_nonpos_of_nonneg_of_nonpos x.le (mul_nonpos_of_nonneg_of_nonpos y h)
  have m := mul_nonpos_of_nonneg_of_nonpos y (mul_nonpos_of_nonneg_of_nonpos x.le h)
  linarith only [w,t,k,l,m]

/-- If an effective divisor has at most half the degree of a big nef
class, then its intersection with the remainder is strictly positive. -/
theorem small_positive {a b : Additive (LineBundleClass X)}
    (ha : a ∈ X.effectiveClasses) (na : a ≠ 0)
    (low : 2 * P.deg a ≤ P.deg b) (nef : 0 ≤ meet K a b)
    (big : 0 < meet K b b) : 0 < meet K a (b-a) := by
  by_contra! h
  rw [meet_sub (K:=K) dim] at h
  have z : 0 ≤ meet K a a := by omega
  have m : 0 ≤ P.deg (b-a-a) := by rw [map_sub,map_sub]; omega
  have n : 0 < meet K (b-a-a) (b-a-a) := by
    simp only [meet_minus (K:=K) dim,meet_sub (K:=K) dim,meet_comm (K:=K) b a]
    omega
  have q := cross_pos (K:=K) dim P (P.pos a ha na) m z n
  rw [meet_sub (K:=K) dim,meet_sub (K:=K) dim] at q
  omega
end

section
/-! Paper II, Lemmas 10.2 and 10.4. One-connectedness for the effective case. -/
variable [IsAlgClosed K] [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X = 2)
  {W : LineBundleClass X} (P : Polarization K W)
include dim P

/-- The case with sections needs only the one-connected divisor
argument. This will force the hypothetical counterexample to have
no sections at all. -/
theorem effective_inverse (h : betti K (1 : LineBundleClass X) 1 = 0)
    (B : LineBundleClass X)
    (eff : Additive.ofMul B ∈ X.effectiveClasses)
    (nef : ∀ a : Additive (LineBundleClass X), a ∈ X.effectiveClasses →
      0 ≤ classIntersectionNumber K X a.toMul B)
    (big : 0 < classIntersectionNumber K X B B) :
    betti K B⁻¹ 1 = 0 := by
  obtain ⟨H,ha⟩ := Scheme.IsProjectiveOver.exists_isAmple K X
  apply connected_vanish dim ha h eff
  intro a b ea eb ua ub e
  have d := congrArg P.deg e
  rw [map_add] at d
  rcases le_total (P.deg a) (P.deg b) with q|q
  · have z := small_positive (K:=K) dim.le P ea ua (b:=Additive.ofMul B) (by omega)
      (nef a ea) big
    rwa [← e,add_sub_cancel_left] at z
  · have z := small_positive (K:=K) dim.le P eb ub (b:=Additive.ofMul B) (by omega)
      (nef b eb) big
    rwa [← e,add_sub_cancel_right,meet_comm (K:=K) b] at z

omit [IsAlgClosed K] P dim [X.IsProjectiveOver K]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] in
theorem degree_negative_empty (D : Polarization K W)
    (A : LineBundleClass X) (a : D.deg (Additive.ofMul A) < 0) :
    betti K A 0 = 0 := by
  by_contra h
  have e := effective_of_sections K (Nat.pos_of_ne_zero h)
  have na : Additive.ofMul A ≠ 0 := by
    intro t
    rw [t,map_zero] at a
    exact lt_irrefl _ a
  exact (D.pos _ e na).not_ge a.le
end

section
/-! Paper II, Lemmas 10.2 and 10.4. From a nef line or fibre to a strictly positive degree. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X ≤ 2)
  (N : Additive (LineBundleClass X))
  (kernel : ∀ a, meet K a N = 0 → meet K a a ≤ 0)
include dim kernel

/-- A single numerical direction with nonpositive perpendicular
suffices, even if its own square is zero. -/
theorem perpendicular {b a : Additive (LineBundleClass X)}
    (p : 0 < meet K b b) (h : meet K a b = 0) : meet K a a ≤ 0 := by
  have g : meet K b N ≠ 0 := fun e => p.not_ge (kernel b e)
  have t := kernel (meet K b N • a - meet K a N • b) (by
    rw [meet_minus (K:=K) dim,meet_zsmul (K:=K) dim,meet_zsmul (K:=K) dim,mul_comm,sub_self])
  simp only [meet_minus (K:=K) dim,meet_sub (K:=K) dim,meet_zsmul (K:=K) dim,
    meet_zsmul_right (K:=K) dim,meet_comm (K:=K) b a,h,mul_zero,sub_zero,zero_sub] at t
  by_contra! q
  have e := mul_pos (sq_pos_of_ne_zero g) q
  have f := mul_nonneg (sq_nonneg (meet K a N)) p.le
  linarith only [e,f,t]

theorem polarization_of_test {W : LineBundleClass X} {H : Additive (LineBundleClass X)}
    (ha : ∀ a, a ∈ X.effectiveClasses → a ≠ 0 → 0 < meet K a H)
    (hb : 0 < meet K H H) (hn : 0 ≤ meet K H N) (nn : 0 ≤ meet K N N)
    (nef : ∀ a, a ∈ X.effectiveClasses → 0 ≤ meet K a N)
    (neg : meet K (Additive.ofMul W) N < 0) : Nonempty (Polarization K W) := by
  let m := max 0 (meet K (Additive.ofMul W) H) + 1
  have hm : 0 ≤ m := by omega
  let B := H + m • N
  have major : 0 < meet K B B := by
    have f : ∀ a b c : Additive (LineBundleClass X), meet K (a+b) c = meet K a c + meet K b c :=
      fun _ _ _ => classIntersectionNumber_mul_left K dim _ _ _
    dsimp [B]
    rw [f,meet_plus (K:=K) dim,meet_zsmul_right (K:=K) dim,meet_zsmul (K:=K) dim,
      meet_plus (K:=K) dim,meet_comm (K:=K) N H,meet_zsmul_right (K:=K) dim]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hb (mul_nonneg hm hn))
      (mul_nonneg hm (add_nonneg hn (mul_nonneg hm nn)))
  let f : Additive (LineBundleClass X) →+ ℤ :=
    AddMonoidHom.mk' (fun c => meet K c B) (fun _ _ =>
      classIntersectionNumber_mul_left K dim _ _ _)
  refine ⟨⟨f,?_,fun a t => perpendicular (K:=K) dim N kernel major t,?_⟩⟩
  · intro a ea na
    change 0 < meet K a (H + m • N)
    rw [meet_plus (K:=K) dim,meet_zsmul_right (K:=K) dim]
    exact add_pos_of_pos_of_nonneg (ha a ea na) (mul_nonneg hm (nef a ea))
  change meet K (Additive.ofMul W) (H + m • N) < 0
  rw [meet_plus (K:=K) dim,meet_zsmul_right (K:=K) dim]
  have u := mul_le_mul_of_nonneg_left (show meet K (Additive.ofMul W) N ≤ -1 by omega) hm
  simp only [mul_neg,mul_one] at u
  omega
end

end
end EPI.Incidence.Adjoint
