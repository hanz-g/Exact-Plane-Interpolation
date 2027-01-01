import EPI.DirectInstances

/-! A uniform vanishing test below the critical strip. The two degree
bounds apply before choosing the reduced rectangle, so they also handle
negative transformed degrees. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open EPIShared.ActualAtSitesMatrix BiranII Module
variable {d m H Q T : ℕ} {K : Type*} [Field K] [CharZero K]

theorem second_degree {a : Contact → K} (reg : Regular a)
    {v : Col H Q → K} (ord : OldOrder a v T) (nv : v ≠ 0) :
    20*T ≤ Q+20*H := by
  have nz : backward a v ≠ 0 := by
    change backwardLinear a H Q v ≠ 0
    exact fun h => nv ((backward_injective a) (h.trans (map_zero (backwardLinear a H Q)).symm))
  have b := (natDegree_le_of_dvd (remove_fibers a reg.separated reg.den_ne v ord) nz).trans
    (backward_degree a v).1
  rwa [zMap,coe_mapRingHom,natDegree_map,natDegree_pow,delta_degree,mul_comm T] at b

variable [IsAlgClosed K]

theorem first_degree {c : K} {v : BasisIndex d → K} (g : Good c m v) (nv : v ≠ 0) :
    20*m ≤ 6*d+2*(d/6) := by
  have nz : numerator c d v ≠ 0 := fun h =>
    nv ((num_inj c d) (h.trans (map_zero (numerator c d)).symm))
  have div : Bivariate.swap (C (product (param c)^m)) ∣ Bivariate.swap (numerator c d v) := by
    obtain ⟨b,hb⟩ := divides g
    rw [hb,map_mul]
    exact dvd_mul_right _ _
  have nn : Bivariate.swap (numerator c d v) ≠ 0 :=
    Bivariate.swap.injective.ne (by simpa using nz)
  have a := (natDegree_le_of_dvd div nn).trans ((bidegree_iff _).mp (num_bound c v)).2
  rwa [Bivariate.swap_C,natDegree_map,natDegree_pow,product_degree,mul_comm m] at a

theorem negative_special (gap : 721*d < 2280*m) {v : BasisIndex d → K}
    (g : Good 0 m v) : v = 0 := by
  by_contra nv
  have h := first_degree g nv
  obtain ⟨H,hH⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨T,hT⟩ := Nat.exists_eq_add_of_le (show m ≤ 2*(d/6) by omega)
  obtain ⟨z,hz⟩ := into_target g (w := d%6) (by omega) hT.symm hH
  have nz : z.val ≠ 0 := by
    intro hn
    rw [hn,show encode (0 : Col H (d/6) → K) = 0 from map_zero (encodeLinear K _ _),
      mul_zero] at hz
    exact nv ((num_inj 0 d) (hz.trans (map_zero (numerator 0 d)).symm))
  have reg : Regular (param (0 : K)) := by
    rw [show param (0 : K) = coords K by ext;exact add_zero _]
    exact coords_regular K
  have b := second_degree reg z.property.1 nz
  omega

theorem negative_dimension (gap : 721*d < 2280*m) :
    genericDim (fun _ : Fin 10 => m) (d+1) = 0 := by
  have b := plane_le_special (0 : Ω) d m
  have h : LinearMap.ker (atParam (motion (0 : Ω) d m) 0).mulVecLin = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun v hv => negative_special gap ((motion_special _ v).mp hv)
  rw [h] at b
  simpa using b

end
end EPI.Roster.Direct
