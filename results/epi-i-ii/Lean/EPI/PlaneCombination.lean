import EPI.SexticMotionMatrix

/-! A degree d homogeneous family over any coefficient ring. The
weight of the motion parameter compensates for the sextic exponent. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {K S R : Type*} [Field K] [CommRing S] [CommRing R] {d : ℕ}

def packet (a : BasisIndex d) (r w x y : S) :=
  r^(d/6-power a) * mono a w x y * curve w x y ^ power a

def combination (f : K →+* S) (v : BasisIndex d → K) (r w x y : S) :=
  ∑ a, f (v a) * packet a r w x y

theorem packet_hom (a : BasisIndex d) (r b w x y : S) :
    packet a r (b*w) (b*x) (b*y) = b^d * packet a r w x y := by
  rw [packet,packet,mono_scale,curve_hom,mul_pow,← pow_mul]
  conv_rhs => lhs; rw [← weight a,pow_add,pow_add,pow_add]
  rw [pow_add,pow_add]
  ring

theorem combination_hom (f : K →+* S) (v : BasisIndex d → K) (r b w x y : S) :
    combination f v r (b*w) (b*x) (b*y) = b^d * combination f v r w x y := by
  rw [combination,combination,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [packet_hom,mul_left_comm]

theorem combination_map (f : K →+* S) (g : S →+* R)
    (v : BasisIndex d → K) (r w x y : S) :
    g (combination f v r w x y) = combination (g.comp f) v (g r) (g w) (g x) (g y) := by
  simp only [combination,packet,curve,map_sum,map_add,map_sub,map_ofNat,map_mul,map_pow,
    mono_map,RingHom.comp_apply]

def affine (r : K) (v : BasisIndex d → K) : EPIOneMarkedRees.R K :=
  combination MvPolynomial.C v (MvPolynomial.C r) 1 (MvPolynomial.X 0) (MvPolynomial.X 1)

def affineLinear (r : K) (d : ℕ) : (BasisIndex d → K) →ₗ[K] EPIOneMarkedRees.R K where
  toFun := affine r
  map_add' v u := by simp only [affine,combination,Pi.add_apply,map_add,add_mul,
    Finset.sum_add_distrib]
  map_smul' b v := by simp only [affine,combination,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    MvPolynomial.smul_eq_C_mul,map_mul,mul_assoc,Finset.mul_sum]

open EPIOneMarkedRees

def subPlane (f : K →+* S) (x y : S) :=
  MvPolynomial.eval₂Hom f (markCoordinate (x,y))

theorem sub_affine (f : K →+* S) (v : BasisIndex d → K) (r : K) (x y : S) :
    subPlane f x y (affine r v) = combination f v (f r) 1 x y := by
  have z : (subPlane f x y).comp MvPolynomial.C = f :=
    RingHom.ext fun _ => MvPolynomial.eval₂Hom_C ..
  rw [affine,combination_map,z,map_one,subPlane,MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C]
  rfl

end
end EPI.Roster.Direct
