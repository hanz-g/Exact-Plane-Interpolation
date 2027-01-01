import EPI.SeamProductPull

/-! A primitive solution is automatically in the first frame chart for the fast equation, and in the second for the slow pole. -/
namespace EPI.Incidence.Coble.BridgeProduct
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.ProjectiveRows
open Polynomial Bridge
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K] {e : FieldOfDefinition →+* K}
variable {ι : Type*} [Fintype ι] {f : ι → A} {i j : ι} {σ : A →+* B}

variable {U V : Matrix2 A} {S T : Bin A} {r : Fin 11 → A}
variable {a b c d u v x y : A}

theorem primitive (h : IsUnit U.det) (k : IsCoprime u v) :
    IsCoprime (U.left u v) (U.right u v) := by
  obtain ⟨x,y,p⟩ := k
  obtain ⟨z,q⟩ := isUnit_iff_exists_inv.mp h
  refine ⟨z*(x*U.t-y*U.q),z*(y*U.s-x*U.r),?_⟩
  simp only [Matrix2.left,Matrix2.right]
  unfold Matrix2.det at q
  linear_combination z*(U.s*U.t-U.r*U.q)*p + q

theorem no_common {I : Ideal A} (h : I.IsPrime) (l : IsCoprime x y)
    (a : x ∈ I) (b : y ∈ I) : False := by
  obtain ⟨s,t,k⟩ := l
  have m := I.add_mem (I.mul_mem_left s a) (I.mul_mem_left t b)
  exact unit_outside h isUnit_one (k ▸ m)

theorem first_unit (k : IsCoprime x y) (p : productAt r x y = 0) : IsUnit x := by
  by_contra h
  obtain ⟨I,w,g⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (mt Ideal.span_singleton_eq_top.mp h)
  have a := g (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨i,t⟩ := inside w.isPrime (f:=fun i => y-r i*x) p
  apply no_common w.isPrime k a
  simpa using I.add_mem t (I.mul_mem_left (r i) a)

theorem second_unit (k : IsCoprime x y) (p : x = 0) : IsUnit y := by
  obtain ⟨s,t,w⟩ := k
  rw [p,mul_zero,zero_add] at w
  exact IsUnit.of_mul_eq_one_right _ w
end
end EPI.Incidence.Coble.BridgeProduct
