import EPIEllipticTateLinePeriodDisc

/-! Test a marked line by affine Tate coordinates off the identity, or by its coefficient of the ordinate at infinity. No chosen theta representative occurs in the test. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise
variable {hq} (r : PlaneCoordinates q hq)
open EPI.Elliptic.MarkedChart
variable (S : Type*) [Field S] [Algebra K S]


variable {S}
def Incident (q u : Kˣ) (a b c : S) : Prop :=
  (u ∈ Subgroup.zpowers q → c = 0) ∧
  (u ∉ Subgroup.zpowers q → a + b * algebraMap K S (tateUniformizationX q u) +
    c * algebraMap K S (tateUniformizationY q u) = 0)

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem infinite_incident (a b : S) : Incident q 1 a b 0 :=
  ⟨fun _ => rfl,fun h => (h (Subgroup.one_mem _)).elim⟩

theorem PlaneCoordinates.incident {a b c : S} (j : Incident q u a b c) :
    r.evaluate u a b c = 0 := by
  unfold evaluate
  by_cases h : u ∈ Subgroup.zpowers q
  · have z : atValue S hq (by decide) u r.z = 0 := by
      rw [atValue,r.base,(tateTheta_eq_zero_iff _ _ hq).mpr h,zero_pow (by decide : 3 ≠ 0),map_zero]
    have k := congrArg constantCoeff (r.specialize S u)
    simp only [map_add,map_mul,map_pow,over_constant,z,mul_zero,
      zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),add_zero] at k
    rw [z,eq_zero_of_pow_eq_zero k.symm,j.1 h,mul_zero,mul_zero,zero_mul,add_zero,add_zero]
  obtain ⟨_,x,y⟩ := r.affine S h
  rw [x,y]
  linear_combination atValue S hq (by decide) u r.z * j.2 h

end
end EPI.Elliptic.TateLine
