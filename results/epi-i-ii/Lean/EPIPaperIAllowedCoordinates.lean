import EPIPaperIWeightedCoordinates
import EPIPaperICrossingProfiles

/-! Read the two crossing conditions as coefficient divisibilities on
the curve. The equation of the other component may be a unit. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t g : A} {p q w u m r : ℕ} {ρ : A →+* B}

variable {a b : ℕ}

def factor (y : A) (q p a b w : ℕ) (i : Fin (w/q+1)) :=
  y^order q p a b i.val

theorem allowed_expansion (x y t : A) (hq : 0 < q) (p a b w : ℕ) (g : A) :
    g ∈ allowed x y t q p a b w ↔
    ∃ d, g - weightedSum x t q w (d * factor y q p a b w) ∈
      initialWeightIdeal x t q (w+1) := by
  let J := initialWeightIdeal x t q (w+1)
  let M (i : Fin (w/q+1)) := x^i.val * factor y q p a b w i * t^(w-q*i.val)
  have e : allowed x y t q p a b w = J ⊔ Submodule.span A (Set.range M) := by
    unfold allowed
    congr 1
    apply congrArg (Submodule.span A)
    ext v
    constructor
    · rintro ⟨h,k,l,rfl⟩
      have s : h ≤ w/q := (Nat.le_div_iff_mul_le hq).mpr (by rw [Nat.mul_comm];omega)
      refine ⟨⟨h,Nat.lt_succ_of_le s⟩,?_⟩
      change x^h * y^order q p a b h * t^(w-q*h) = _
      rw [show w-q*h=k by omega]
    · rintro ⟨i,rfl⟩
      have s := (Nat.le_div_iff_mul_le hq).mp (Nat.le_of_lt_succ i.isLt)
      rw [Nat.mul_comm] at s
      exact ⟨i.val,w-q*i.val,Nat.add_sub_of_le s,rfl⟩
  have l (d : Fin (w/q+1) → A) :
      weightedSum x t q w (d * factor y q p a b w) = ∑ i, d i • M i := by
    change (∑ i, (d i * factor y q p a b w i) * (x^i.val*t^(w-q*i.val))) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul]
    unfold M
    ring
  rw [e,Submodule.mem_sup]
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    obtain ⟨d,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hv
    exact ⟨d,by rw [l,add_sub_cancel_right];exact hu⟩
  · rintro ⟨d,h⟩
    refine ⟨_,h,_,?_,sub_add_cancel _ _⟩
    exact (Submodule.mem_span_range_iff_exists_fun A).mpr ⟨d,(l d).symm⟩

def classOf (hg : g ∈ initialWeightIdeal x t q w) : gradedPiece x t q w :=
  ⟨(initialWeightIdeal x t q (w+1)).mkQ g, g,hg,rfl⟩

theorem class_eq (hg : g ∈ initialWeightIdeal x t q w) (d : Fin (w/q+1) → A) :
    classOf hg = grClass x t q w d ↔
      g - weightedSum x t q w d ∈ initialWeightIdeal x t q (w+1) :=
  Subtype.ext_iff.trans (Submodule.Quotient.eq _)

variable [IsDomain A] [IsDomain B]

theorem Parameter.allowed_iff (P : Parameter ρ t) (hx : ρ x ≠ 0) (hq : 0 < q)
    (hg : g ∈ initialWeightIdeal x t q w) :
    g ∈ allowed x y t q p a b w ↔
    ∀ i, Ideal.Quotient.mk (baseCurve x t) y ^ order q p a b i.val ∣
      P.coordinates hx w hq (classOf hg) i := by
  let π := Ideal.Quotient.mk (baseCurve x t)
  rw [allowed_expansion x y t hq p a b w g]
  constructor
  · rintro ⟨d,h⟩ i
    rw [(class_eq hg _).mpr h, P.coordinates_read]
    change π y ^ order q p a b i.val ∣ π (d i * y ^ order q p a b i.val)
    rw [map_mul,map_pow]
    exact dvd_mul_left _ _
  · intro h
    choose z hz using h
    choose d hd using fun i => Ideal.Quotient.mk_surjective (z i)
    refine ⟨d,(class_eq hg _).mp ((P.coordinates hx w hq).injective ?_)⟩
    rw [P.coordinates_read]
    funext i
    change _ = π (d i * y ^ order q p a b i.val)
    rw [hz,map_mul,map_pow,mul_comm (π (d i))]
    exact congrArg (_ * ·) (hd i).symm

end
end EPI.Incidence.Coble.TwoWeights
