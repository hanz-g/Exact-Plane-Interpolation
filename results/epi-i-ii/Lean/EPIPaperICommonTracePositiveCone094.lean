import EPIPaperICommonNefPlaneCoordinates093

/-! I 2.6. Numerical one-connectedness on the plane tower. -/

namespace EPI.Incidence.SurfaceTrace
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

section
/-! Paper I, Proposition 2.6. Positivity for a decomposition of a class in the positive cone. -/
variable {ι : Type*} [Fintype ι]

/-- A class with nonnegative square and nonzero signed coordinates
has a nonzero hyperplane coefficient. -/
theorem degree_ne {d : ℤ} {m : ι → ℤ} (h : 0 ≤ d*d - ∑ i, m i*m i)
    (ne : d = 0 → m ≠ 0) : d ≠ 0 := by
  intro a
  apply ne a
  subst d
  ext i
  have q := Finset.single_le_sum (f := fun j => m j*m j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  change m i = 0
  by_contra b
  have := mul_self_pos.mpr b
  norm_num at h
  omega

/-- The combination which cancels the first coordinate has
nonpositive square. The calculation uses integral coefficients. -/
theorem cancel_degree (d e : ℤ) (m n : ι → ℤ) :
    e^2 * (d*d - ∑ i, m i*m i) + d^2 * (e*e - ∑ i, n i*n i) -
      2*d*e*(d*e - ∑ i, m i*n i) ≤ 0 := by
  have h : 0 ≤ ∑ i, (e*m i-d*n i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have q : (∑ i, (e*m i-d*n i)^2) =
      e^2 * (∑ i, m i*m i) + d^2 * (∑ i, n i*n i) -
        2*d*e*(∑ i, m i*n i) := by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [q] at h
  linarith

theorem positive_split_aux {x y z d e : ℤ} (a : 0 ≤ x+z) (b : 0 < y+z)
    (nd : 0 ≤ x → d ≠ 0)
    (q : e^2*x + d^2*y - 2*d*e*z ≤ 0) : 0 < z := by
  by_contra! hz
  have hy : 0 < y := by omega
  rcases (show 0 ≤ x by omega).eq_or_lt with h|h
  · have h₀ : z = 0 := by omega
    have p := mul_pos (sq_pos_of_ne_zero (nd h.le)) hy
    rw [← h,h₀] at q
    linarith
  · have g : 0 < x*y-z^2 := by
      have s := mul_pos h b
      have t := mul_nonpos_of_nonpos_of_nonneg hz a
      linarith
    have t := mul_pos (sq_pos_of_ne_zero (nd h.le)) g
    have r := mul_nonpos_of_nonneg_of_nonpos h.le q
    linarith [sq_nonneg (e*x-d*z)]
end

section
/-! Paper I, Proposition 2.6. One-connectedness on a plane tower without a Hodge index assumption. -/
variable {ι : Type*} [Fintype ι] (P : PlaneData K ι X)
  [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X ≤ 2)
include P dim

theorem positive_cross {A B : LineBundleClass X} (ne : A ≠ 1)
    (a : 0 ≤ classIntersectionNumber K X A A + classIntersectionNumber K X A B)
    (b : 0 < classIntersectionNumber K X B B + classIntersectionNumber K X A B) :
    0 < classIntersectionNumber K X A B := by
  obtain ⟨d,m,rfl⟩ := signed_surj P A
  obtain ⟨e,n,rfl⟩ := signed_surj P B
  simp only [pairing_int P dim] at a b ⊢
  refine positive_split_aux a b ?_ (cancel_degree d e m n)
  intro h
  refine degree_ne h ?_
  intro hd hm
  subst d m
  exact ne (signed_zero P)

/-- A nef and big effective class on a plane tower is numerically
one-connected. Only nonnegativity on the two pieces is used. -/
theorem positive_split {A B : LineBundleClass X} (p : A ≠ 1) (q : B ≠ 1)
    (a : 0 ≤ classIntersectionNumber K X A (A*B))
    (b : 0 ≤ classIntersectionNumber K X B (A*B))
    (h : 0 < classIntersectionNumber K X (A*B) (A*B)) :
    0 < classIntersectionNumber K X A B := by
  have e : classIntersectionNumber K X B A = classIntersectionNumber K X A B :=
    by rw [classIntersectionNumber_comm]
  rw [classIntersectionNumber_mul_left K dim] at h
  simp only [classIntersectionNumber_mul_right K dim,e] at a b h
  by_cases r : 0 < classIntersectionNumber K X B B + classIntersectionNumber K X A B
  · exact positive_cross P dim p a r
  · rw [← e]
    apply positive_cross P dim q
    · rw [e]
      omega
    · rw [e]
      omega
end

end
end EPI.Incidence.SurfaceTrace
