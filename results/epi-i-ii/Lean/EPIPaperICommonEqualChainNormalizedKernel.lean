import EPIPaperICommonEqualChainTwoNodeKernel

/-! I, §§7–8. A linear equivalence from the Taylor kernel onto the normalized polynomial vectors. Membership may be tested at the two nodes and the marked chart. -/

namespace EPI.FastChain.EqualRay
noncomputable section
set_option autoImplicit false
open Finset Polynomial Module
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open EPI.Incidence.Coble EPI.Mixed
universe u v
variable {K : Type u} [Field K] {d n : ℕ}
  {b : Fin 3 → K} {E : ℤ} {p : ℕ → K[X]}
  {t : EPI.Moment.Rotation.Model d n} {S : Subdivision t} {N : ℕ}

section
/-! Embed the actual kernel into all polynomial columns with no free tail coefficients. -/
def project (t : EPI.Moment.Rotation.Model d n) (b : Fin 3 → K) (E : ℤ) :
    Space t b E →ₗ[K] (Fin t.a → K[X]) :=
  LinearMap.pi (read t b E)

def extendColumns (f : Fin t.a → K[X]) (i : ℕ) : K[X] :=
  if h : i < t.a then f ⟨i,h⟩ else 0

theorem extendColumns_at (f : Fin t.a → K[X]) (i : Fin t.a) : extendColumns (t:=t) f i = f i :=
  dite_eq_left i.isLt

theorem project_injective (ha : ∀ i, b i ≠ 0) :
    Function.Injective (project t b E) := by
  intro y x h
  apply read_unique (p:=extendColumns (t:=t) (project t b E x)) ha
  · intro i
    rw [extendColumns_at,← h]
    rfl
  · intro i
    rw [extendColumns_at]
    rfl

theorem projected_iff (hb : Function.Injective b) (ha : ∀ i, b i ≠ 0) (f : Fin t.a → K[X]) :
    f ∈ LinearMap.range (project t b E) ↔
      PoleBounds t b E (extendColumns (t:=t) f) ∧ Marked t (extendColumns (t:=t) f) := by
  rw [kernel_iff hb ha]
  constructor
  · rintro ⟨x,rfl⟩
    have e (i : Fin t.a) : read t b E i x = extendColumns (t:=t) (project t b E x) i :=
      (extendColumns_at (t:=t) (project t b E x) i).symm
    exact ⟨x,e,fun _ h => read_unique ha h e⟩
  · rintro ⟨x,h,_⟩
    exact ⟨x,funext fun i => (h i).trans (extendColumns_at (t:=t) _ i)⟩
end

section
/-! The normalized submodule is defined by the local tests on polynomial vectors. Its inverse to the matrix kernel is linear. -/
variable (hb : Function.Injective b) (ha : ∀ i, b i ≠ 0)

def normalized (t : EPI.Moment.Rotation.Model d n) (E : ℤ)
    (hb : Function.Injective b) (ha : ∀ i, b i ≠ 0) :
    Submodule K (Fin t.a → K[X]) :=
  (LinearMap.range (project t b E)).copy
    {f | PoleBounds t b E (extendColumns (t:=t) f) ∧ Marked t (extendColumns (t:=t) f)}
    (Set.ext fun f => (projected_iff hb ha f).symm)

theorem normalized_eq :
    normalized t E hb ha = LinearMap.range (project t b E) := by
  exact Submodule.copy_eq _ _ _

def kernelEquiv (t : EPI.Moment.Rotation.Model d n) (E : ℤ)
    (hb : Function.Injective b) (ha : ∀ i, b i ≠ 0) :
    Space t b E ≃ₗ[K] normalized t E hb ha :=
  (LinearEquiv.ofInjective (project t b E) (project_injective ha)).trans
    (LinearEquiv.ofEq _ _ (normalized_eq hb ha).symm)

theorem kernelEquiv_apply (y : Space t b E) (i : Fin t.a) :
    (kernelEquiv t E hb ha y).val i = read t b E i y := rfl

theorem normalized_dim :
    finrank K (normalized t E hb ha) = finrank K (Space t b E) :=
  (kernelEquiv t E hb ha).symm.finrank_eq
end

section
/-! No truncation convention outside the consecutive columns affects membership. -/
theorem normalized_iff (hb : Function.Injective b) (ha : ∀ i, b i ≠ 0)
    {f : Fin t.a → K[X]} (hf : ∀ i : Fin t.a, f i = p i) :
    f ∈ normalized t E hb ha ↔ PoleBounds t b E p ∧ Marked t p := by
  rw [normalized_eq,kernel_iff hb ha]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,hf,fun _ h => read_unique ha h hf⟩
  · rintro ⟨x,h,_⟩
    exact ⟨x,funext fun i => (h i).trans (hf i).symm⟩

theorem normalized_iff_cleared (hb : Function.Injective b) (ha : ∀ i, b i ≠ 0)
    {f : Fin t.a → K[X]} (hf : ∀ i : Fin t.a, f i = p i) :
    f ∈ normalized t E hb ha ↔ Cleared t b E p ∧ Marked t p := by
  rw [normalized_iff hb ha hf,poles_iff_cleared hb ha]
end

section
/-! The local description in arbitrary trivializations, on the full polynomial ambient space. -/
variable {a : Chart (b 0) p t.r.n (PowerSeries K)} {c : Chart (b 1) p t.r.n (PowerSeries K)}
    {g : Chart (b 2) p t.r.n (PowerSeries K)} {h : Chart 0 (backwards N p) t.r.n (PowerSeries K)}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (write flag)
variable {m k : ℕ} {w : ℕ → ℕ} {R : Type v} [CommRing R]
  {V : ModuleCat.{v} R} {B D : Basis Bool R V} {x : R}
variable [IsDomain R] {φ : K[X] →+* R} {w₀ : Rˣ}

theorem normalized_iff_nodes (S : Subdivision t)
    (hN : ∀ i, i ≤ t.r.n → (p i).natDegree ≤ N)
    (ha : a.t ∣ a.f) (hc : c.t ∣ 1-c.f) (hg : g.t ∣ g.f) (hh : h.t ∣ 1+h.f)
    (ua : a.t = PowerSeries.X) (uc : c.t = PowerSeries.X)
    (ug : g.t = PowerSeries.X) (uh : h.t = PowerSeries.X)
    {y : Fin (t.r.n+1) → R} (hx : φ X ≠ 0) (hu : ¬ IsUnit (φ X))
    (hy : write B t.r.n (fun j => (w₀:R) * φ (p j)) = write D t.r.n y)
    (hd : D.repr (B true - B false) true ∈ Ideal.span {φ X} ^ 3)
    (hb : Function.Injective b) (hb' : ∀ i, b i ≠ 0)
    {f : Fin t.a → K[X]} (hf : ∀ i : Fin t.a, f i = p i) :
    f ∈ normalized t E hb hb' ↔
    (AtNode a c (inner 15 S.k) (S.big.degree t.r.n) (first t 0 t.r.n) (first t 1 t.r.n) ∧
    AtNode g h (inner 5 S.k) (S.small.degree t.r.n)
      (first t 2 t.r.n) ((N:ℤ)-(E+Line.total (first t) t.r.n))) ∧
    y ∈ flag (Ideal.span {φ X}) (weight t) t.r.n := by
  rw [normalized_iff hb hb' hf,bothNodes_iff S hN ha hc hg hh ua uc ug uh,
    mark_iff hx hu hy hd]
end

end
end EPI.FastChain.EqualRay
