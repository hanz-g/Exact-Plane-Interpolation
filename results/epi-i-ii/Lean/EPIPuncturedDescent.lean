import EPIChartLocalizationTest

/-! Descent across two principal opens over an arbitrary coefficient ring. -/
namespace EPI.Incidence.Coble.Hartogs
noncomputable section
set_option autoImplicit false
open EPIOneMarkedRees MvPolynomial
variable {R : Type*} [CommRing R] {x y : R}

def Saturated (x y : R) : Prop := ∀ z, x ∣ y * z → x ∣ z

theorem Saturated.mul_right {z : R} (a : Saturated x y) (b : Saturated x z) :
    Saturated x (y * z) := by
  intro r e
  rw [mul_assoc] at e
  exact b _ (a _ e)

theorem Saturated.pow_right (a : Saturated x y) (m : ℕ) : Saturated x (y ^ m) := by
  induction m with
  | zero => intro r e; simpa using e
  | succ m ih => rw [pow_succ]; exact ih.mul_right a

theorem Saturated.mul_left {z : R} (a : Saturated x y) (b : Saturated z y)
    (hx : IsLeftRegular x) : Saturated (x * z) y := by
  rintro r ⟨s,e⟩
  obtain ⟨t,rfl⟩ := a r ⟨z * s,by rw [e,mul_assoc]⟩
  rw [mul_left_comm, mul_assoc] at e
  obtain ⟨u,hu⟩ := b t ⟨s,hx e⟩
  exact ⟨u,by rw [hu,mul_assoc]⟩

theorem Saturated.pow_left (a : Saturated x y) (hx : IsLeftRegular x) (n : ℕ) :
    Saturated (x ^ n) y := by
  induction n with
  | zero => intro r _; simp
  | succ n ih => rw [pow_succ']; exact a.mul_left ih hx

theorem inject (hx : IsLeftRegular x) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.Away x S] : Function.Injective (algebraMap R S) := by
  intro a b h
  obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers x) S).mp h
  obtain ⟨n,hn⟩ := c.property
  rw [← hn] at hc
  exact hx.pow n hc

variable {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R T]

theorem descend (hx : IsLeftRegular x) (hy : IsLeftRegular y) (h : Saturated x y)
    [IsLocalization.Away x A] [IsLocalization.Away y B] [IsLocalization.Away (x*y) T]
    (u : A →+* T) (v : B →+* T)
    (hu : ∀ a, u (algebraMap R A a) = algebraMap R T a)
    (hv : ∀ b, v (algebraMap R B b) = algebraMap R T b)
    {s : A} {t : B} (e : u s = v t) :
    ∃! r : R, algebraMap R A r = s ∧ algebraMap R B r = t := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj x s
  obtain ⟨m,b,hb⟩ := IsLocalization.Away.surj y t
  have eq : y ^ m * a = x ^ n * b := by
    apply inject (hx.mul hy) T
    rw [map_mul, map_mul, ← hu a, ← hv b, ← ha, ← hb, map_mul, map_mul]
    simp only [map_pow,hu,hv,e]
    rw [mul_left_comm _ (v t), mul_left_comm (_ ^ n) (v t), mul_comm (_ ^ m)]
  obtain ⟨r,hr⟩ := ((h.pow_right m).pow_left hx n) a ⟨b,eq⟩
  have er : algebraMap R A r = s := by
    apply ((IsLocalization.Away.algebraMap_isUnit x (S := A)).pow n).mul_left_inj.mp
    rw [ha, hr, map_mul, map_pow, mul_comm]
  refine ⟨r,⟨er,?_⟩,fun q hq => inject hx A (hq.1.trans er.symm)⟩
  rw [hr,mul_left_comm] at eq
  have eb := hx.pow n eq
  apply ((IsLocalization.Away.algebraMap_isUnit y (S := B)).pow m).mul_left_inj.mp
  rw [hb, ← eb, map_mul, map_pow, mul_comm]

end
end EPI.Incidence.Coble.Hartogs
