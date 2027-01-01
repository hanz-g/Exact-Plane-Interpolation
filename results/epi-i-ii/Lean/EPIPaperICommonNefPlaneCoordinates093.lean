import EPIPaperICommonNefSurface093
import EPIPaperICommonNefClosedCone

/-! I, 9.2. Polarization and the real boundary ray in signed plane coordinates. -/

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
/-! I, 9.2. Picard coordinates with signed multiplicities and the actual Euler polynomial. -/
variable {ι : Type*} [Fintype ι]

/-- Signed coordinates on a plane blown up at a finite sequence of points.
The convention is dH − ∑ mᵢEᵢ and Eᵢ denotes total transform. The
construction on towers below supplies all these fields. -/
structure PlaneData (ι : Type*) [Fintype ι] (X : Scheme.{u}) [X.Over (Spec (.of K))] where
  classes : (ℤ × (ι → ℤ)) →+ Additive (LineBundleClass X)
  onto : Function.Surjective classes
  euler_eq : ∀ d m, 2 * euler K (classes (d,m)).toMul =
    (d+1)*(d+2) - ∑ i, m i*(m i+1)
  line_section : 0 < betti K (classes (1,0)).toMul 0

variable {K} (Y : PlaneData K ι X)

abbrev signedClass (d : ℤ) (m : ι → ℤ) := (Y.classes (d,m)).toMul

def marksOf : Marks ι X where
  toFun a := Y.classes ((a.1:ℤ),fun i => (a.2 i:ℤ))
  map_zero' := by simp; exact map_zero Y.classes
  map_add' a b := by
    rw [← map_add]
    apply congrArg
    ext <;> simp

theorem system_eq (d : ℕ) (m : ι → ℕ) :
    system (marksOf Y) d m = signedClass Y d (fun i => m i) := rfl

theorem signed_mul (d e : ℤ) (m b : ι → ℤ) :
    signedClass Y (d+e) (m+b) = signedClass Y d m * signedClass Y e b :=
  congrArg Additive.toMul (map_add Y.classes (d,m) (e,b))

theorem signed_surj (B : LineBundleClass X) :
    ∃ d m, signedClass Y d m = B := by
  obtain ⟨⟨d,m⟩,h⟩ := Y.onto (Additive.ofMul B)
  exact ⟨d,m,congrArg Additive.toMul h⟩

theorem signed_zero : signedClass Y 0 0 = 1 := congrArg Additive.toMul (map_zero Y.classes)

include Y in
theorem euler_unit : euler K (1 : LineBundleClass X) = 1 := by
  have q := Y.euler_eq 0 0
  change 2 * euler K (signedClass Y 0 0) = _ at q
  rw [signed_zero] at q
  have z : 2 * euler K (1 : LineBundleClass X) = 2 := by simpa using q
  omega
end

section
/-! I, 9.2. Recovering the signed intersection form by polarizing Euler characteristics. -/
variable {K} {ι : Type*} [Fintype ι] (Y : PlaneData K ι X)

theorem triangle_polarize (m b : ι → ℤ) :
    ∑ i, (m+b) i*((m+b) i+1) =
      (∑ i, m i*(m i+1)) + (∑ i, b i*(b i+1)) + 2 * ∑ i, m i*b i := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  ring

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X ≤ 2)
include dim

theorem pairing_int (d e : ℤ) (m b : ι → ℤ) :
    classIntersectionNumber K X (signedClass Y d m) (signedClass Y e b) =
      d*e - ∑ i, m i*b i := by
  have u : ∀ p r, 2 * euler K (signedClass Y p r) =
      (p+1)*(p+2) - ∑ i, r i*(r i+1) := Y.euler_eq
  have v := u (d+e) (m+b)
  rw [signed_mul,triangle_polarize] at v
  have q := eulerCharBelow_mul K dim (signedClass Y d m) (signedClass Y e b)
  have r := euler_unit Y
  have t := u d m
  have h := u e b
  unfold euler at v t h r
  linarith only [v,t,h,q,r]

theorem pairing_real (d e : ℤ) (m b : ι → ℤ) :
    cross K (signedClass Y d m) (signedClass Y e b) =
      (d:ℝ)*e - ∑ i, (m i:ℝ)*b i := by
  unfold cross
  exact_mod_cast pairing_int Y dim d e m b
end

section
/-! I, 9.2. The diagonal unit sphere is the null cone in actual Picard coordinates. -/
variable {K} {ι : Type*} [Fintype ι] (Y : PlaneData K ι X)
variable (w : ι → ℝ)

def axes : Option ι → LineBundleClass X
  | none => system (marksOf Y) 1 0
  | some i => system (marksOf Y) 0 (Pi.single i 1)

def weights : Option ι → ℝ
  | none => 1
  | some i => w i

theorem test_eq_along (B : LineBundleClass X) :
    realTest K (axes Y) (weights w) B = along K (marksOf Y) B w := by
  rw [realTest,Fintype.sum_option]
  simp only [weights,axes,one_mul]
  rfl

theorem axis_line : axes Y none = signedClass Y 1 0 := by
  rw [axes,system_eq]
  simp
  rfl

theorem axis_point (i : ι) :
    axes Y (some i) = signedClass Y 0 (Pi.single i 1) := by
  rw [axes,system_eq,Nat.cast_zero]
  suffices e : (fun j => ((Pi.single i 1 : ι → ℕ) j : ℤ)) = Pi.single i 1 by rw [e]
  funext j
  by_cases a : j = i
  · subst j
    simp
  simp [Pi.single_eq_of_ne a]

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X ≤ 2)
include dim

theorem test_signed (d : ℤ) (m : ι → ℤ) :
    realTest K (axes Y) (weights w) (signedClass Y d m) =
      d - ∑ i, w i * m i := by
  rw [realTest,Fintype.sum_option,axis_line,pairing_real Y dim]
  simp only [axis_point,pairing_real Y dim,weights,Pi.zero_apply,Int.cast_zero,
    Int.cast_one,one_mul,zero_mul,Finset.sum_const_zero,sub_zero,zero_sub,mul_neg,
    Finset.sum_neg_distrib,← sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem test_square (q : ∑ i, w i^2 = 1) : realSquare K (axes Y) (weights w) = 0 := by
  rw [realSquare,Fintype.sum_option,axis_line,test_signed Y w dim]
  simp only [axis_point,test_signed Y w dim,weights,Pi.zero_apply,Int.cast_zero,
    Int.cast_one,one_mul,mul_zero,Finset.sum_const_zero,sub_zero,zero_sub,mul_neg,
    Finset.sum_neg_distrib,← sub_eq_add_neg]
  rw [sub_eq_zero,← q]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp
end

end
end EPI.Incidence.Coble.GeometricNef.Points
