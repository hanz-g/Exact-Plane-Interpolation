import EPIPaperICommonChainLocalBounds
import EPIPaperICommonSymmetricDirectionProfile

/-! Recover every marked jet from a generic order and the third-order direction at the horizontal prime. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Finset Polynomial Module
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open EPI.Moment.Line (column clear Source)
universe u
variable {K : Type*} [Field K] {R : Type u} [CommRing R] [IsDomain R] {r : Series}
  {b : Fin 3 → K} {E : ℤ} {p : ℕ → K[X]} {n : ℕ}

section
/-! Translate the actual symmetric form by the direction vector. Reversal of the order is explicit. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
variable {V : ModuleCat.{u} R} {B D : Basis Bool R V}
  {a v : Fin (n+1) → R}

omit [IsDomain R] in
theorem difference_basis (B : Basis Bool R V) :
    ∃ D : Basis Bool R V, D false = B true - B false ∧ D true = B false := by
  let L := (B.coord true).smulRight (B false)
  have h (x : V) : L (L x) = 0 := by
    simp [L,LinearMap.smulRight_apply,Basis.coord_apply]
  let f : V ≃ₗ[R] V :=
    LinearEquiv.ofLinearMap (LinearMap.id - L) (LinearMap.id + L)
      (by ext x; simp [h]) (by ext x; simp [h])
  have he (x : V) : f x = x - B.coord true x • B false := rfl
  refine ⟨flipB (B.map f),?_,?_⟩
  · rw [flipB_zero,Basis.map_apply,he]
    simp [Basis.coord_apply]
  rw [flipB_one,Basis.map_apply,he]
  simp [Basis.coord_apply]

omit [IsDomain R] in
theorem translate_frame (f : D false = B true-B false) (t : D true = B false)
    (h : write B n a = write D n v) (i : Fin (n+1)) :
    v i.rev = ∑ j : Fin (n+1), (j.val.choose i.val:R)*a j := by
  have h₀ : B false = (1:R) • D true + (0:R) • D false := by simp [t]
  have h₁ : B true = (1:R) • D true + (1:R) • D false := by simp [t,f]
  have w := reversed D v
  have z : write B n a = write (flipB D) n (v ∘ Fin.rev) := by
    rw [h];exact w.symm
  rw [← flipB_one D] at h₀ h₁
  rw [← flipB_zero D] at h₀ h₁
  have k := congrFun (frame_read z h₀ h₁) i
  simpa only [Function.comp_apply,act_eq,pairTerm,map_one,map_zero,one_mul,zero_mul,
    add_zero,one_pow,mul_one,coeff_one_add_X_pow,mul_comm] using k
end

section
/-! Only the direction modulo the third power is needed to recover all translated jet divisibilities. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
variable {V : ModuleCat.{u} R} {B D : Basis Bool R V}
  {a v : Fin (n+1) → R}
variable {w : ℕ → ℕ} {t : R}

omit [IsDomain R] in
theorem translated_orders (hw : Monotone w) (hs : ∀ i, w (i+1) ≤ w i+3)
    (h : write B n a = write D n v)
    (hf : v ∈ flag (Ideal.span {t}) w n)
    (hc : D.repr (B true - B false) true ∈ Ideal.span {t} ^ 3) (i : Fin (n+1)) :
    t^(w (n-i.val)) ∣ ∑ j : Fin (n+1), (j.val.choose i.val:R)*a j := by
  obtain ⟨G,e,f⟩ := difference_basis B
  let x := (write G n).symm (write D n v)
  have he : write G n x = write D n v := (write G n).apply_symm_apply _
  rw [← e] at hc
  have hx := (direction_iff hw hs G D hc he).mpr hf
  rw [← translate_frame e f (h.trans he.symm) i]
  have z : x i.rev ∈ Ideal.span {t} ^ w i.rev.val := hx _
  rw [show i.rev.val = n - i.val by rw [Fin.val_rev];omega,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton] at z
  exact z

omit [IsDomain R] in
theorem translated_scalar (φ : K[X] →+* R) (c : R) (j : ℕ) :
    c*φ (translated (n+1) j p) =
      ∑ i : Fin (n+1), (i.val.choose j:R)*(c*φ (p i)) := by
  simp only [translated,Algebra.smul_def,algebraMap_eq,map_sum,map_mul,map_natCast,mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  ring
end

section
/-! A flag in the limiting local frame suffices. No chosen lift of its higher derivatives is required. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
variable {w : ℕ → ℕ}

def AtMark (n : ℕ) (p : ℕ → K[X]) (w : ℕ → ℕ) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (φ : K[X] →+* R)
    (V : ModuleCat.{u} R) (B D : Basis Bool R V) (c : Rˣ) (v : Fin (n+1) → R),
    φ X ≠ 0 ∧ ¬ IsUnit (φ X) ∧
    D.repr (B true - B false) true ∈ Ideal.span {φ X} ^ 3 ∧
    write B n (fun j => (c:R) * φ (p j)) = write D n v ∧
    v ∈ flag (Ideal.span {φ X}) w n

theorem AtMark.jets (h : AtMark.{u} r.n p w)
    (hw : Monotone w) (hs : ∀ i, w (i+1) ≤ w i + 3)
    (he : ∀ i, i < r.a → r.q i = w (r.n-i)) : JetOrders r p := by
  obtain ⟨R,_,_,φ,V,B,D,c,v,ht,hu,hc,g,f⟩ := h
  intro j hj
  have hn : r.n + 1 = r.a := by unfold Series.n;omega
  have k := translated_orders hw hs g f hc ⟨j,by omega⟩
  rw [← translated_scalar φ (c:R) j] at k
  change φ X ^ w (r.n-j) ∣ (c:R) * φ (translated (r.n+1) j p) at k
  rw [hn] at k
  have o : φ (X-C 0) ≠ 0 := by simpa using ht
  have y : ¬ IsUnit (φ (X-C 0)) := by simpa using hu
  have b := branch_order (n:=r.q j) (f:=translated r.a j p) o y
  rw [map_zero,sub_zero] at b
  apply b.mp
  rw [he j hj]
  exact c.isUnit.dvd_mul_left.mp k
end

section
/-! A horizontal prime untouched by the denominators detects generic orders before reduction, with no uniform power to clear. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
variable {w : ℕ → ℕ}
variable {A S : Type*} [CommRing A] [IsDomain A] [CommRing S] [Algebra A S]
  {M : Submonoid A} [IsLocalization M S] {t : A}

theorem order_descent (m : ∀ a : M, ¬ t ∣ (a:A)) (ht : Prime t)
    {x : A} (h : algebraMap A S t ^ n ∣ algebraMap A S x) : t^n ∣ x := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨⟨z,d⟩,hd⟩ := IsLocalization.surj M q
  change q * algebraMap A S d.val = algebraMap A S z at hd
  have e : algebraMap A S (d.val * x) = algebraMap A S (t^n * z) := by
    rw [map_mul,hq,mul_comm, mul_assoc,hd,map_mul,map_pow]
  obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists M S).mp e
  apply ht.pow_dvd_of_dvd_mul_left n (m d)
  apply ht.pow_dvd_of_dvd_mul_left n (m c)
  rw [hc,mul_left_comm]
  exact dvd_mul_right _ _

omit [IsDomain R] in
theorem flag_at_mark (m : ∀ a : M, ¬ t ∣ (a:A)) (ht : Prime t)
    {a : Fin (n+1) → A} (ρ : A →+* R) {u : R} (e : u ∣ ρ t)
    (h : (algebraMap A S) ∘ a ∈ flag (Ideal.span {algebraMap A S t}) w n) :
    ρ ∘ a ∈ flag (Ideal.span {u}) w n := by
  intro i
  have b : algebraMap A S (a i) ∈ Ideal.span {algebraMap A S t} ^ w i.val := h i
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at b
  change ρ (a i) ∈ Ideal.span {u} ^ w i.val
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact (pow_dvd_pow_of_dvd e _).trans (by simpa only [map_pow] using map_dvd ρ (order_descent m ht b))
end

end
end EPI.FastChain
