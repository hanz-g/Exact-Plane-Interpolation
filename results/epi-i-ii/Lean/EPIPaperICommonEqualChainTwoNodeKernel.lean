import EPIPaperICommonEqualChainMarkedEquivalence

/-! I, §§7.1–7.5. The two nodes and the marked flag characterize the entire polynomial jet kernel, with unique coefficient reconstruction. -/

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
/-! The actual Taylor equations force the translated orders and recover the factored polynomial in every column. -/
variable {v₀ v₁ : Space t b E}

theorem read_source (h : ∀ i : Fin t.a, read t b E i v₀ = p i) (i : ℕ) (hi : i < t.a) :
    Line.column t.a E (Line.total t.P) t.R (Line.clear t.a t.P b) i v₀.val = p i :=
  h ⟨i,hi⟩

theorem read_cleared (h : ∀ i : Fin t.a, read t b E i v₀ = p i) :
    Cleared t b E p := by
  intro i
  have z := read_source h i i.isLt
  rw [Line.column_eq _ i.isLt] at z
  exact ⟨v₀.val i,z⟩

theorem read_marked (h : ∀ i : Fin t.a, read t b E i v₀ = p i) :
    Marked t p := by
  intro j hj
  apply X_pow_dvd_iff.mpr
  intro a ha
  have z := congrFun (congrFun (LinearMap.mem_ker.mp v₀.property) ⟨j,hj⟩) ⟨a,ha⟩
  rw [EPI.Moment.Rotation.Model.jets,Line.taylorJets,Line.oriented_apply] at z
  refine Eq.trans ?_ z
  rw [translated,← lcoeff_apply,map_sum,functional]
  refine sum_congr rfl fun i hi => ?_
  rw [read_source h _ (mem_range.mp hi),map_smul,smul_eq_mul,lcoeff_apply]
  rfl
end

section
/-! Exact recognition of the normalized polynomial data, without choosing the source tuple in advance. -/
variable {v₀ v₁ : Space t b E}

theorem read_unique (ha : ∀ i, b i ≠ 0)
    (h : ∀ i : Fin t.a, read t b E i v₀ = p i) (e : ∀ i : Fin t.a, read t b E i v₁ = p i) :
    v₀ = v₁ := by
  apply Subtype.ext
  exact ((cleared_iff_source ha).mp (read_cleared h)).unique (read_source h) (read_source e)

theorem kernel_iff (hb : Function.Injective b) (ha : ∀ i, b i ≠ 0) :
    PoleBounds t b E p ∧ Marked t p ↔ ∃! y : Space t b E, ∀ i : Fin t.a, read t b E i y = p i := by
  constructor
  · rintro ⟨hp,hm⟩
    obtain ⟨S⟩ := subdivision t
    obtain ⟨z,hz⟩ := (hp.branches S).kernel hb ha hm.atMark
    exact ⟨z,hz,fun _ e => read_unique ha e hz⟩
  · rintro ⟨z,hz,_⟩
    exact ⟨(read_cleared hz).poles ha,read_marked hz⟩

theorem branch_flag_iff (S : Subdivision t) (hb : Function.Injective b) (ha : ∀ i, b i ≠ 0) :
    Branches.{u} S b E p ∧ AtMark.{u} t.r.n p (weight t) ↔
      ∃! y : Space t b E, ∀ i : Fin t.a, read t b E i y = p i := by
  rw [branches_iff,atMark_iff,kernel_iff hb ha]
end

section
/-! Two completed special nodes plus the marked flag in any compatible local frame describe the full kernel. -/
variable {a : Chart (b 0) p t.r.n (PowerSeries K)} {c : Chart (b 1) p t.r.n (PowerSeries K)}
    {g : Chart (b 2) p t.r.n (PowerSeries K)} {h : Chart 0 (backwards N p) t.r.n (PowerSeries K)}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (write flag)
variable {m k : ℕ} {w : ℕ → ℕ} {R : Type v} [CommRing R]
  {V : ModuleCat.{v} R} {B D : Basis Bool R V} {x : R}
variable [IsDomain R] {φ : K[X] →+* R} {w₀ : Rˣ}

theorem twoNodes_flag_iff (S : Subdivision t)
    (hN : ∀ i, i ≤ t.r.n → (p i).natDegree ≤ N)
    (ha : a.t ∣ a.f) (hc : c.t ∣ 1-c.f) (hg : g.t ∣ g.f) (hh : h.t ∣ 1+h.f)
    (ua : a.t = PowerSeries.X) (uc : c.t = PowerSeries.X)
    (ug : g.t = PowerSeries.X) (uh : h.t = PowerSeries.X)
    {y : Fin (t.r.n+1) → R} (hx : φ X ≠ 0) (hu : ¬ IsUnit (φ X))
    (hy : write B t.r.n (fun j => (w₀:R) * φ (p j)) = write D t.r.n y)
    (hd : D.repr (B true - B false) true ∈ Ideal.span {φ X} ^ 3)
    (hb : Function.Injective b) (hb' : ∀ i, b i ≠ 0) :
    (AtNode a c (inner 15 S.k) (S.big.degree t.r.n) (first t 0 t.r.n) (first t 1 t.r.n) ∧
    AtNode g h (inner 5 S.k) (S.small.degree t.r.n)
      (first t 2 t.r.n) ((N:ℤ)-(E+Line.total (first t) t.r.n))) ∧
    y ∈ flag (Ideal.span {φ X}) (weight t) t.r.n ↔
    ∃! y : Space t b E, ∀ i : Fin t.a, read t b E i y = p i := by
  rw [bothNodes_iff S hN ha hc hg hh ua uc ug uh,
    mark_iff hx hu hy hd,kernel_iff hb hb']
end

end
end EPI.FastChain.EqualRay
