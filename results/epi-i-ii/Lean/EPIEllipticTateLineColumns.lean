import EPIEllipticTateLineProportional

/-! Two translated pairs on the double period. The common scalar is chosen to agree at the mark. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}


omit [CompleteSpace K] [IsUltrametricDist K] in
theorem sq_lt (hq : ‖(q : K)‖ < 1) : ‖((q^2 : Kˣ) : K)‖ < 1 := by
  rw [Units.val_pow_eq_pow_val,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq (by decide)

def left (q p z : Kˣ) : K := ↑p * tateTheta (q^2) (-((p^2)⁻¹)*z)
def right (q p z : Kˣ) : K := tateTheta (q^2) (-(q*(p^2)⁻¹)*z)

def det (q p z : Kˣ) : K :=
  left q 1 z * right q p z - right q 1 z * left q p z

omit [IsUltrametricDist K] in
theorem left_rep (hq : ‖(q : K)‖ < 1) (p : Kˣ) :
    Represents (sq_lt hq) ((p^2)⁻¹) 1 (left q p) :=
  (show Represents (sq_lt hq) ((p^2)⁻¹) 1
    (fun z => tateTheta (q^2) (-((p^2)⁻¹)*z)) from
      ⟨by decide,single _ _,value_single _ _⟩).smul (p:K)

omit [IsUltrametricDist K] in
theorem right_rep (hq : ‖(q : K)‖ < 1) (p : Kˣ) :
    Represents (sq_lt hq) (q*(p^2)⁻¹) 1 (right q p) :=
  ⟨by decide,single _ _,value_single _ _⟩

theorem det_rep (hq : ‖(q : K)‖ < 1) (p : Kˣ) :
    Represents (sq_lt hq) (-(p/q)⁻¹ * -p⁻¹) 2 (det q p) := by
  have a := (left_rep hq 1).mul (right_rep hq p)
  have b := (right_rep hq 1).mul (left_rep hq p)
  simp only [one_pow,inv_one,mul_one,one_mul] at a b
  rw [neg_mul_neg,inv_div,div_eq_mul_inv,mul_assoc,← mul_inv,← sq]
  exact a.sub b

end
end EPI.Elliptic.TateLine
