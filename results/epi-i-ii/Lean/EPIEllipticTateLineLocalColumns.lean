import EPIEllipticTateLineAllOrders
import EPIEllipticTateLineRecoverScalars

/-! Keep both columns on the double cover and on one formal disc. Their values agree at the mark, so both coordinate differences are divisible by the parameter. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

open PowerSeries
local notation "P₀" => PowerSeries K

open Homogeneous
variable {n N : ℕ} {l r L R δ : PowerSeries K}
  {v : Fin (n+1) → Kˣ → K} {T : Fin (n+1) → PowerSeries K}
  {J : Disc (sq_lt hq) p}


structure Columns (J : Disc (sq_lt hq) p) (l r L R : P₀) : Prop where
  first : J.sys.has 1 1 (left q 1,l)
  second : J.sys.has q 1 (right q 1,r)
  shifted : J.sys.has ((p^2)⁻¹) 1 (left q p,L)
  shifted' : J.sys.has ((p^2)⁻¹*q) 1 (right q p,R)

omit [IsUltrametricDist K] in
theorem Disc.columns (J : Disc (sq_lt hq) p) :
    ∃ l r L R, Columns (hq:=hq) J l r L R := by
  have a := left_rep hq (1:Kˣ)
  have b := right_rep hq (1:Kˣ)
  have w := right_rep hq p
  simp only [one_pow,inv_one,mul_one] at a b
  rw [mul_comm q] at w
  obtain ⟨l,hl⟩ := J.exists_germ a
  obtain ⟨r,hr⟩ := J.exists_germ b
  obtain ⟨L,hL⟩ := J.exists_germ (left_rep hq p)
  obtain ⟨R,hR⟩ := J.exists_germ w
  exact ⟨l,r,L,R,hl,hr,hL,hR⟩

omit [IsUltrametricDist K] in
theorem Columns.agree (c : Columns (hq:=hq) J l r L R) :
    X ∣ L-l ∧ X ∣ R-r := by
  rw [X_dvd_iff,X_dvd_iff,map_sub,map_sub,J.value c.first,J.value c.second,
    J.value c.shifted,J.value c.shifted',(at_mark q p).1,(at_mark q p).2,sub_self,sub_self]
  exact ⟨rfl,rfl⟩

omit [IsUltrametricDist K] in
theorem Columns.determinant (c : Columns (hq:=hq) J l r L R) :
    J.sys.has (detWeight q p) 2 (det q p,l*R-r*L) := by
  have f := J.sys.mul c.first c.shifted'
  have g := J.sys.mul c.second c.shifted
  rw [one_mul,mul_comm ((p^2)⁻¹)] at f
  rw [detWeight,neg_mul_neg,inv_div,div_eq_mul_inv,mul_assoc,← mul_inv,← sq]
  rw [show det q p = left q 1 * right q p + -(right q 1 * left q p) by
    funext z;exact sub_eq_add_neg _ _,sub_eq_add_neg]
  exact J.sys.add f (J.sys.neg g)

end
end EPI.Elliptic.TateLine
