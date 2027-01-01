import EPIEllipticTateLineDegreeOneJet

/-! The first d+1 coefficients detect every degree-d theta section, without excluding the exceptional multiplier O(dP). -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
local notation "P₀" => PowerSeries K
open scoped Pointwise

include hq

theorem theta_bound (hd : 0 < d) (f : Space q c d)
    (z : X^(d+1) ∣ taylor 2 p f.val) : f = 0 := by
  induction d, hd using Nat.le_induction generalizing c with
  | base => exact one_jet hq f z
  | succ d hd ih =>
    obtain ⟨r,rfl⟩ : ∃ r : Kˣ, c = r * -p⁻¹ := ⟨c/(-p⁻¹),(div_mul_cancel _ _).symm⟩
    obtain ⟨g,h,w⟩ := lower_jet hq hd f z
    rw [← w,ih g h,map_zero]

def readTheta (hq : ‖(q:K)‖ < 1) (p c : Kˣ) (hd : 0 < d) :
    Space q c d →ₗ[K] P₀ where
  toFun f := taylor 2 p f.val
  map_add' f g := taylor_add (hq:=hq) hd f g p 2
  map_smul' a f := by
    have w : ScalarSection q p c d f.val (taylor 2 p f.val) :=
      ⟨f.property,fun i => moment_sum (hq:=hq) hd f p 2 i⟩
    exact ((w.scale a).realize hq hd).2

theorem readTheta_range (hd : 0 < d) (p c : Kˣ) :
    LinearMap.range (readTheta hq p c hd) = germs q p c d := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    exact mem_germs hq hd f p
  exact fun _ z => exists_germ hq hd z

theorem readTheta_faithful (hd : 0 < d) (h : d < e) (p c : Kˣ) (f : Space q c d)
    (v : X^e ∣ readTheta hq p c hd f) : f = 0 :=
  theta_bound hq hd f ((pow_dvd_pow X h).trans v)

end
end EPI.Elliptic.TateLine
