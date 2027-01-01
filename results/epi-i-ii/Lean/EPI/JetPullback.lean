import EPI.PlaneDegree

/-! Pull a marked-ideal power through an arbitrary polynomial path
with invertible first coordinate. Denominators descend by primality. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
open EPIOneMarkedRees
variable {K S : Type*} [Field K] [CommRing S] {d m : ℕ}

theorem sub_ideal {p : K × K} {x y u : S} {f : K →+* S}
    (hx : u ∣ x - f p.1) (hy : u ∣ y - f p.2) :
    (markedIdeal p).map (subPlane f x y) ≤ Ideal.span {u} := by
  rw [Ideal.map_le_iff_le_comap,markedIdeal,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe,Ideal.mem_comap,markedGenerator,map_sub,subPlane,MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C,Ideal.mem_span_singleton]
  fin_cases i
  · exact hx
  exact hy

theorem affine_order {p : K × K} {x y u : S} {f : K →+* S}
    (hx : u ∣ x - f p.1) (hy : u ∣ y - f p.2) {v : BasisIndex d → K} {r : K}
    (h : affine r v ∈ markedIdeal p ^ m) :
    u^m ∣ combination f v (f r) 1 x y := by
  have g := Ideal.mem_map_of_mem (subPlane f x y) h
  rw [Ideal.map_pow,sub_affine] at g
  have z := (pow_le_pow_left (sub_ideal hx hy) m) g
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at z
  exact z

theorem homogeneous_order {p : K × K} {w x y u : S} {f : K →+* S}
    (hw : IsUnit w) (hx : u ∣ x - w * f p.1) (hy : u ∣ y - w * f p.2)
    {v : BasisIndex d → K} {r : K} (h : affine r v ∈ markedIdeal p ^ m) :
    u^m ∣ combination f v (f r) w x y := by
  let a := ↑(hw.unit⁻¹) * x
  let b := ↑(hw.unit⁻¹) * y
  have xa : w*a = x := by rw [show a = ↑(hw.unit⁻¹) * x from rfl,← mul_assoc,hw.mul_val_inv,one_mul]
  have yb : w*b = y := by rw [show b = ↑(hw.unit⁻¹) * y from rfl,← mul_assoc,hw.mul_val_inv,one_mul]
  have ha : u ∣ a - f p.1 := by rw [← hw.dvd_mul_left,mul_sub,xa];exact hx
  have hb : u ∣ b - f p.2 := by rw [← hw.dvd_mul_left,mul_sub,yb];exact hy
  have e := combination_hom f v (f r) w 1 a b
  rw [mul_one,xa,yb] at e
  rw [e]
  exact dvd_mul_of_dvd_right (affine_order ha hb h) _

theorem path_order {p : K × K} {w x y : K[X]} {b : K}
    (hw : w.eval b ≠ 0) (hx : x.eval b = w.eval b * p.1)
    (hy : y.eval b = w.eval b * p.2) {v : BasisIndex d → K} {r : K}
    (h : affine r v ∈ markedIdeal p ^ m) :
    (X-C b)^m ∣ combination C v (C r) w x y := by
  let g := algebraMap K[X] (Localization.Away w)
  have n : ¬ X-C b ∣ w := fun e => hw (dvd_iff_isRoot.mp e)
  apply away_dvd (prime_X_sub_C b) n
  rw [combination_map]
  apply homogeneous_order (f := g.comp C) (IsLocalization.Away.algebraMap_isUnit w) _ _ h
  · have a : X-C b ∣ x-w*C p.1 := by
      rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_mul,eval_C,hx,sub_self]
    simpa only [map_sub,map_mul,RingHom.comp_apply] using map_dvd g a
  have a : X-C b ∣ y-w*C p.2 := by
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_mul,eval_C,hy,sub_self]
  simpa only [map_sub,map_mul,RingHom.comp_apply] using map_dvd g a

end
end EPI.Roster.Direct
