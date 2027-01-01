import EPI.RulingDegree

/-! A weighted contact in any coefficient field. The affine test also
controls a homogeneous substitution whose first coordinate is a unit.
Localization is used only away from the prime testing that contact. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K S : Type*} [Field K] [CommRing S] {H Q t : ℕ}

def AtContact (v : Col H Q → K) (a : K) (t : ℕ) : Prop :=
  ∀ j, (X - C a)^(t-2*j) ∣ graph v j

theorem expansion (v : Col H Q → K) :
    encode v = ∑ j ∈ Finset.range (Q+1), C (graph v j) * (X - C (X^2))^j := by
  have deg : (taylor (X^2) (encode v)).natDegree < Q+1 := by
    rw [natDegree_taylor]
    exact Nat.lt_succ_of_le (encode_bounded v).1
  have g := (taylor (X^2) (encode v)).as_sum_range_C_mul_X_pow' deg
  have e := congrArg (taylor (-(X^2))) g
  rw [taylor_taylor,neg_add_cancel,taylor_zero,map_sum] at e
  rw [e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_encode,taylor_apply,mul_comp,C_comp,pow_comp,X_comp,map_neg,sub_eq_add_neg]

theorem sub_expansion (v : Col H Q → K) (f : K[X] →+* S) (y : S) :
    substitute f y (encode v) = ∑ j ∈ Finset.range (Q+1),
      eval₂ (f.comp C) y (graph v j) * (f X-y^2)^j := by
  rw [expansion,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,map_pow,map_sub,sub_C,sub_Z,sub_C,eval₂_pow,eval₂_X]

theorem affine_order (v : Col H Q → K) {a : K} (h : AtContact v a t)
    (f : K[X] →+* S) (p y : S) (hy : p ∣ y - f (C a)) (hz : p^2 ∣ f X - y^2) :
    p^t ∣ substitute f y (encode v) := by
  rw [sub_expansion]
  apply Finset.dvd_sum
  intro j _
  have g := map_dvd (eval₂RingHom (f.comp C) y) (h j)
  rw [map_pow,map_sub,coe_eval₂RingHom,eval₂_X,eval₂_C,RingHom.comp_apply] at g
  have h₁ := dvd_trans (pow_dvd_pow_of_dvd hy (t-2*j)) g
  have h₂ := pow_dvd_pow_of_dvd hz j
  rw [← pow_mul] at h₂
  apply dvd_trans _ (mul_dvd_mul h₁ h₂)
  rw [← pow_add]
  exact pow_dvd_pow _ (by omega)

theorem homogeneous_order (v : Col H Q → K) {a : K} (h : AtContact v a t)
    (f : K[X] →+* S) (p x y : S) (hx : IsUnit x)
    (hy : p ∣ y - x * f (C a)) (hz : p^2 ∣ f X * x^2 - y^2) :
    p^t ∣ homogeneous v f x y := by
  let u := ↑(hx.unit⁻¹) * y
  have xy : x*u = y := by rw [show u = ↑(hx.unit⁻¹) * y from rfl,← mul_assoc,hx.mul_val_inv,one_mul]
  have hu : p ∣ u - f (C a) := by
    rw [← hx.dvd_mul_left,mul_sub,xy]
    exact hy
  have hw : p^2 ∣ f X - u^2 := by
    rw [← (hx.pow 2).dvd_mul_left,mul_sub,← mul_pow,xy,mul_comm (x^2)]
    exact hz
  have d := affine_order v h f p u hu hw
  rw [← homogeneous_one] at d
  have z := dvd_mul_of_dvd_right d (x^H)
  rw [← homogeneous_scalar,mul_one,xy] at z
  exact z

theorem away_dvd {R : Type*} [CommRing R] [IsDomain R] {p x b : R}
    (hp : Prime p) (hx : ¬p ∣ x)
    (h : (algebraMap R (Localization.Away x) p)^t ∣ algebraMap R (Localization.Away x) b) :
    p^t ∣ b := by
  let f := algebraMap R (Localization.Away x)
  obtain ⟨c,hc⟩ := h
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj x c
  have z : f (b*x^n) = f (p^t*a) := by
    rw [map_mul,map_mul,map_pow,map_pow]
    change f b = f p ^ t * c at hc
    change c * f x ^ n = f a at ha
    rw [hc,mul_assoc,ha]
  obtain ⟨m,hm⟩ := IsLocalization.Away.exists_of_eq x z
  apply hp.pow_dvd_of_dvd_mul_right t (fun h => hx (hp.dvd_of_dvd_pow h)) (b := x^n)
  apply hp.pow_dvd_of_dvd_mul_left t (fun h => hx (hp.dvd_of_dvd_pow h)) (a := x^m)
  rw [hm]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem prime_order [IsDomain S] (v : Col H Q → K) {a : K} (h : AtContact v a t)
    (f : K[X] →+* S) {p : S} (hp : Prime p) (x y : S) (hx : ¬p ∣ x)
    (hy : p ∣ y - x*f (C a)) (hz : p^2 ∣ f X*x^2-y^2) :
    p^t ∣ homogeneous v f x y := by
  let g := algebraMap S (Localization.Away x)
  apply away_dvd hp hx
  rw [homogeneous_map]
  apply homogeneous_order v h _ _ _ _ (IsLocalization.Away.algebraMap_isUnit x)
  · simpa only [map_sub,map_mul,RingHom.comp_apply] using map_dvd g hy
  · simpa only [map_pow,map_mul,map_sub,RingHom.comp_apply] using map_dvd g hz

end
end EPI.Roster.Transform
