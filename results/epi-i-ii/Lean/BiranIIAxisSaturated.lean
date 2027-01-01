import BiranIIKrullTorsion

/-! Fractional elements whose product with the whole point ideal is regular. -/
namespace BiranII
open Module
noncomputable section
variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  (T : Frame K A) (p : A →ₐ[K] K)

omit [CharZero K] in
theorem axis_nonzero : centerFun p T.x ≠ 0 := by
  intro e
  have u := congrArg T.X e
  rw [centerFun,map_sub,T.xx,derivation_constant _ T.hx,sub_zero,map_zero] at u
  have b := congrArg p u
  rw [map_one,map_zero] at b
  exact one_ne_zero b

theorem axis_saturated [IsNoetherianRing A] (h : cotangentIdentity T p)
    (a : A) (m : ∀ s ∈ atPoint p, centerFun p T.x ∣ s*a) :
    centerFun p T.x ∣ a := by
  let x := centerFun p T.x
  have e : chartMove T p (0,1) a = 0 := by
    obtain ⟨v,hv⟩ := m _ (center_mem p T.y)
    have g := congrArg (chartMove T p (0,1)) hv
    rw [map_mul,map_mul,chart_parameter,axis_vanish_x,zero_mul] at g
    exact (mul_eq_zero.mp g).resolve_left PowerSeries.X_ne_zero
  apply Ideal.mem_span_singleton.mp
  apply krull_torsion (atPoint p)
  · exact fun s hs => Ideal.mem_span_singleton.mpr (m s hs)
  intro n
  obtain ⟨b,hb⟩ := axis_division T p h n e
  exact ⟨x*b,Ideal.mem_span_singleton.mpr (dvd_mul_right x b),hb⟩

end
end BiranII
