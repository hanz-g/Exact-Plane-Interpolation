import EPI.ForwardComparison

/-! Equation (13.4) after transport to the new ruling. The identity holds in the
polynomial ring in T. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H Q P t W : ℕ} {a Φ : Contact → K}

def normalized (a Φ : Contact → K) (v : Col H Q → K) (t W : ℕ) (e : Contact) :=
  C ((tangent a e ^ t * Φ e ^ W)⁻¹) * leading (a e) v t

theorem normalized_degree (a Φ : Contact → K) (v : Col H Q → K) (t W : ℕ) (e : Contact) :
    (normalized a Φ v t W e).natDegree ≤ t/2 :=
  (natDegree_C_mul_le ..).trans (leading_degree _ _ _)

theorem arc_identity [CharZero K] (reg : Regular a) (e : Contact)
    (v : Col H Q → K) (w : Col H P → K) (h : AtContact v (a e) t)
    (he : backward a v = zMap K (delta a ^ t) * encode w) :
    C ((tangent a e * den a e)^t * (tangent a e ^ 2)^H) *
      J a (fun _ => 1) (scale a) w e =
    C (((tangent a e * den a e)^2)^H) * leading (a e) v t := by
  have l := ((delta_initial a e).pow t).mul (forward_initial reg w e)
  have r := (((delta_initial a e).pow 2).pow H).mul (leading_initial h)
  have q := congrArg (arc (a e)) (inverse a v w _ he)
  simp only [map_mul,arc_lift,map_pow] at q
  rw [q,one_mul,show t+2*H = 1*2*H+t by omega] at l
  simpa only [map_pow,map_mul,mul_assoc] using l.unique r

theorem frame_scalar {d b p : K} (hd : d ≠ 0) (hb : b ≠ 0) (hp : p ≠ 0)
    (H t W : ℕ) (U : ℤ) (hu : U = (↑(2*H) : ℤ) - t) :
    (d^t * p^W)⁻¹ * (((d*b)^2)^H)⁻¹ * ((d*b)^t * (d^2)^H) = (b^U*p^W)⁻¹ := by
  rw [hu,zpow_sub₀ hb,zpow_natCast,zpow_natCast,pow_mul]
  simp only [mul_pow]
  field_simp

theorem normalized_J [CharZero K] (reg : Regular a) (e : Contact) (hp : Φ e ≠ 0)
    (v : Col H Q → K) (w : Col H P → K) (h : AtContact v (a e) t)
    (he : backward a v = zMap K (delta a ^ t) * encode w)
    (U : ℤ) (hu : U = (↑(2*H) : ℤ) - t) (W : ℕ) :
    normalized a Φ v t W e = J a (prefactor a Φ U W) (scale a) w e := by
  have hd := reg.tangent_ne e
  have hb := reg.den_ne e
  have n := pow_ne_zero H (pow_ne_zero 2 (mul_ne_zero hd hb))
  have eq := arc_identity reg e v w h he
  rw [normalized,J_smul,prefactor,← frame_scalar hd hb hp H t W U hu,
      map_mul,map_mul,mul_assoc,mul_assoc,eq,← mul_assoc (C ((((tangent a e * den a e)^2)^H)⁻¹)),← map_mul,
      inv_mul_cancel₀ n,map_one,one_mul]

def Compared (a Φ : Contact → K) (v : Col H Q → K) (t W : ℕ) : Prop :=
  ∀ g i, normalized a Φ v t W (g,i,false) = normalized a Φ v t W (g,i,true)

theorem transported_match [CharZero K] (reg : Regular a) (hp : ∀ e, Φ e ≠ 0)
    (v : Col H Q → K) (w : Col H P → K) (h : OldOrder a v t)
    (hc : Compared a Φ v t W) (he : backward a v = zMap K (delta a ^ t) * encode w)
    (U : ℤ) (hu : U = (↑(2*H) : ℤ) - t) (L : ℕ) :
    Matched a (prefactor a Φ U W) (scale a) w L := by
  intro g i k _
  rw [← normalized_J reg _ (hp _) v w (h _) he U hu,
    ← normalized_J reg _ (hp _) v w (h _) he U hu,hc g i]

end
end EPI.Roster.Transform
