import EPI.CobleCancel

/-! The polynomial restrictions to a prime curve and the exact kernel sequence of bounded sections on ten marked points. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module
variable {f g : R K}

theorem sections_mul (d : 0 ≤ a.1) (e : 0 ≤ b.1) (h : f ∈ sections v a)
    (t : g ∈ sections v b) : f*g ∈ sections v (a+b) := by
  obtain ⟨u,y⟩ := mem_sections.mp h
  obtain ⟨l,x⟩ := mem_sections.mp t
  rw [mem_sections]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [Prod.fst_add]
    omega
  intro i
  have z : ordersOf (a+b) i ≤ ordersOf a i + ordersOf b i := by
    simp only [ordersOf,Prod.snd_add,Pi.add_apply]
    omega
  apply Ideal.pow_le_pow_right z
  rw [pow_add]
  exact Ideal.mul_mem_mul (y i) (x i)

abbrev ideal (f : R K) := Ideal.span ({f} : Set (R K))
abbrev Coord (f : R K) := R K ⧸ ideal f
abbrev res (f : R K) : R K →ₐ[K] Coord f := Ideal.Quotient.mkₐ K (ideal f)

def restrictTo (v : Ten → K × K) (f : R K) (b : Div) :
    sections v b →ₗ[K] Coord f := (res f).toLinearMap.domRestrict _

def W (v : Ten → K × K) (f : R K) (b : Div) := LinearMap.range (restrictTo v f b)

instance w_finite (v : Ten → K × K) (f : R K) (b : Div) :
    Module.Finite K (W v f b) := Module.Finite.range _

theorem mem_W {u : Coord f} : u ∈ W v f b ↔ ∃ g ∈ sections v b, res f g = u := by
  constructor
  · rintro ⟨⟨r,h⟩,e⟩
    exact ⟨r,h,e⟩
  rintro ⟨r,h,e⟩
  exact ⟨⟨r,h⟩,e⟩

theorem restriction_mul {x y : Coord f} (d : 0 ≤ a.1) (e : 0 ≤ b.1)
    (h : x ∈ W v f a) (t : y ∈ W v f b) : x*y ∈ W v f (a+b) := by
  obtain ⟨r,u,rfl⟩ := mem_W.mp h
  obtain ⟨s,l,rfl⟩ := mem_W.mp t
  exact mem_W.mpr ⟨r*s,sections_mul d e u l,map_mul _ _ _⟩

theorem res_zero : res f g = 0 ↔ f ∣ g :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem Actual.mem (h : Actual v a f) : f ∈ sections v a :=
  mem_sections.mpr ⟨by rw [← h.degree];omega,fun i => (h.order i).1⟩

theorem Actual.exact (h : Actual v a f) (d : a.1 ≤ b.1) :
    finrank K (W v f b) + finrank K (sections v (b-a)) =
      finrank K (sections v b) := by
  have l : 0 ≤ (b-a).1 := sub_nonneg.mpr d
  let M : sections v (b-a) →ₗ[K] sections v b :=
    ((LinearMap.mulLeft K f).domRestrict _).codRestrict _ fun g => by
      change f * g.val ∈ sections v b
      simpa only [add_sub_cancel] using sections_mul h.effective.1 l h.mem g.property
  have j : Function.Injective M := fun _ _ t =>
    Subtype.ext (mul_left_cancel₀ h.nz (congrArg Subtype.val t))
  have t : LinearMap.ker (restrictTo v f b) = LinearMap.range M := by
    ext q
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    change res f q.val = 0 ↔ _
    rw [res_zero]
    constructor
    · rintro ⟨r,w⟩
      have u : f*r ∈ sections v b := w ▸ q.property
      exact ⟨⟨r,h.divide (h.effective.1.trans d) u⟩,Subtype.ext w.symm⟩
    rintro ⟨r,rfl⟩
    exact ⟨r.val,rfl⟩
  have p := (restrictTo v f b).finrank_range_add_finrank_ker
  rw [t,LinearMap.finrank_range_of_inj j] at p
  exact p

end
end EPI.Incidence.Coble
