import BiranIIGraded

/-! A direct specialization by adjoining the rescaled lower homogeneous parts
    as auxiliary unknowns. This avoids any hypothesis on a left inverse of
    the lower inner evaluation, even when that evaluation has a kernel. -/
namespace BiranII
open Module LinearMap Filter
noncomputable section
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Z] [Module K Z] {k : ℕ}

def raw (U : V →ₗ[K] Lower K k) (A : Lower K k →ₗ[K] Z)
    (W : K → V →ₗ[K] Z) (u : K) : V →ₗ[K] Z :=
  A.comp ((down k u).comp U) + u^k • W u

def separate (U : V →ₗ[K] Lower K k) (A : Lower K k →ₗ[K] Z)
    (W : K → V →ₗ[K] Z) (u : K) : (V × Lower K k) →ₗ[K] Lower K k × Z :=
  (U.coprod (-(up k u))).prod ((W u).coprod A)

theorem separate_eval (U : V →ₗ[K] Lower K k) (A : Lower K k →ₗ[K] Z)
    (W : K → V →ₗ[K] Z) (u : K) (x : V) (y : Lower K k) :
    separate U A W u (x,y) = (U x - up k u y, W u x + A y) := by
  simp [separate, sub_eq_add_neg]

theorem separate_path (U : V →ₗ[K] Lower K k) (A : Lower K k →ₗ[K] Z)
    (W : K → V →ₗ[K] Z) (h : ∀ x, polyPath (fun u => W u x)) (p : V × Lower K k) :
    polyPath (fun u => separate U A W u p) := by
  obtain ⟨x,y⟩ := p
  simp only [separate_eval, sub_eq_add_neg, ← map_neg]
  exact path_prod (path_add (path_const _) (complementary_path (-y)))
    (path_add (h x) (path_const (A y)))

def lifting (U : V →ₗ[K] Lower K k) (u : K) : V →ₗ[K] V × Lower K k :=
  LinearMap.id.prod ((u^k)⁻¹ • ((down k u).comp U))

theorem separate_lift (U : V →ₗ[K] Lower K k) (A : Lower K k →ₗ[K] Z)
    (W : K → V →ₗ[K] Z) {u : K} (hu : u ≠ 0) (x : V) :
    separate U A W u (lifting U u x) = (0, (u^k)⁻¹ • raw U A W u x) := by
  have h : u^k ≠ 0 := pow_ne_zero _ hu
  change separate U A W u (x,(u^k)⁻¹ • down k u (U x)) =
    (0, (u^k)⁻¹ • (A (down k u (U x)) + u^k • W u x))
  rw [separate_eval, map_smul, complementary, inv_smul_smul₀ h, sub_self,
    map_smul, smul_add, inv_smul_smul₀ h, add_comm]

variable [FiniteDimensional K V]

theorem lift_bound (U : V →ₗ[K] Lower K k) (A : Lower K k →ₗ[K] Z)
    (W : K → V →ₗ[K] Z) {u : K} (hu : u ≠ 0) :
    finrank K (ker (raw U A W u)) ≤ finrank K (ker (separate U A W u)) := by
  let X := ker (raw U A W u)
  let Y := ker (separate U A W u)
  have h (x : X) : lifting U u x.val ∈ Y := by
    rw [show Y = ker (separate U A W u) from rfl, LinearMap.mem_ker, separate_lift U A W hu,
      LinearMap.mem_ker.mp x.property, smul_zero]
    rfl
  let f := ((lifting U u).domRestrict X).codRestrict Y h
  have hf : Function.Injective f := by
    intro x y e
    exact Subtype.ext (congrArg (fun a : Y => a.val.1) e)
  exact LinearMap.finrank_le_finrank_of_injective hf

theorem collision_bound (U : V →ₗ[K] Lower K k) (A : Lower K k →ₗ[K] Z)
    (W : K → V →ₗ[K] Z) (h : ∀ x, polyPath (fun u => W u x)) :
    ∀ᶠ u : K in cofinite,
      finrank K (ker (raw U A W u)) ≤ finrank K (ker (separate U A W 0)) := by
  refine ((generic_ker_bound (separate U A W) (separate_path U A W h)).and
    (eventually_cofinite_ne 0)).mono ?_
  exact fun _ hu => (lift_bound U A W hu.2).trans hu.1

end
end BiranII
