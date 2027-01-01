import EPI.PlaneCombination

/-! An explicit map from the weighted homogeneous family into the
original degree layers. No invertibility assumption on this linear map
is needed in the rank argument. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
open BiranII EPIOneMarkedRees
variable {K : Type*} [Field K] {d : ℕ}

section
open MvPolynomial

local notation "x₀" => (MvPolynomial.X 0 : EPIOneMarkedRees.R K)
local notation "x₁" => (MvPolynomial.X 1 : EPIOneMarkedRees.R K)

theorem curve_degree : (curve 1 x₀ x₁).totalDegree ≤ 6 := by
  have k (n : ℕ) [n.AtLeastTwo] : totalDegree (OfNat.ofNat n : EPIOneMarkedRees.R K) ≤ 0 := by
    change totalDegree (n : EPIOneMarkedRees.R K) ≤ 0
    rw [← map_natCast (MvPolynomial.C : K →+* EPIOneMarkedRees.R K),totalDegree_C]
  have su {a b : EPIOneMarkedRees.R K} (u : a.totalDegree ≤ 6) (v : b.totalDegree ≤ 6) :
      (a-b).totalDegree ≤ 6 := (totalDegree_sub ..).trans (max_le u v)
  have ad {a b : EPIOneMarkedRees.R K} (u : a.totalDegree ≤ 6) (v : b.totalDegree ≤ 6) :
      (a+b).totalDegree ≤ 6 := (totalDegree_add ..).trans (max_le u v)
  have mu {a b : EPIOneMarkedRees.R K} {n m : ℕ} (u : a.totalDegree ≤ n) (v : b.totalDegree ≤ m) :
      (a*b).totalDegree ≤ n+m := (totalDegree_mul ..).trans (Nat.add_le_add u v)
  have px (n : ℕ) : (x₀^n).totalDegree ≤ n :=
    (totalDegree_pow ..).trans (by rw [totalDegree_X,mul_one])
  have py (n : ℕ) : (x₁^n).totalDegree ≤ n :=
    (totalDegree_pow ..).trans (by rw [totalDegree_X,mul_one])
  simp only [curve,one_pow,mul_one,one_mul]
  refine su (su (su (ad (su (mu (px 2) (py 4)) ?_) ?_) ?_) ?_) ?_
  · exact (mu (k 62742241) (px 5)).trans (by decide)
  · exact (mu (mu (k 64825464) (px 3)) (totalDegree_X _).le).trans (by decide)
  · exact (mu (mu (k 2083136) (totalDegree_X _).le) (py 2)).trans (by decide)
  · exact (py 5).trans (by decide)
  exact (k 5277319168).trans (by decide)

theorem packet_degree (a : BasisIndex d) (r : K) :
    (packet a (MvPolynomial.C r) 1 x₀ x₁).totalDegree ≤ d := by
  have c₀ := totalDegree_pow x₀ (ix a)
  have c₁ := totalDegree_pow x₁ (iy a)
  rw [totalDegree_X] at c₀ c₁
  have p := (totalDegree_pow (curve 1 x₀ x₁) (power a)).trans
    (Nat.mul_le_mul_left _ curve_degree)
  rw [packet,mono,one_pow,one_mul,← map_pow]
  refine (totalDegree_mul ..).trans (le_trans
    (Nat.add_le_add ((totalDegree_mul ..).trans
      (Nat.add_le_add (totalDegree_C _).le ((totalDegree_mul ..).trans
        (Nat.add_le_add c₀ c₁)))) p) ?_)
  have f := weight a
  omega

theorem affine_degree (r : K) (v : BasisIndex d → K) : (affine r v).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro a _
  exact (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add];exact packet_degree a r)

end

def lower (r : K) (d : ℕ) : (BasisIndex d → K) →ₗ[K] Lower K (d+1) :=
  (PolynomialJet.bounded K d).symm.toLinearMap.comp
    ((affineLinear r d).codRestrict (MvPolynomial.restrictTotalDegree (Fin 2) K d)
      fun v => (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (affine_degree r v))

theorem lower_apply (r : K) (v : BasisIndex d → K) :
    PolynomialJet.polynomial K (d+1) (lower r d v) = affine r v := by
  let f : MvPolynomial.restrictTotalDegree (Fin 2) K d :=
    ⟨affine r v,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (affine_degree r v)⟩
  exact congrArg Subtype.val ((PolynomialJet.bounded K d).apply_symm_apply f)

end
end EPI.Roster.Direct
