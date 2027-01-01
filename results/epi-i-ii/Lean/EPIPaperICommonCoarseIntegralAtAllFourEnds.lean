import EPIPaperICommonCoarseOrdersToIntegrality

/-! I, §7.5. Evaluate the same pivot matrix on the three Taylor arcs and the reciprocal arc. It is integral after normalization at every end. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
universe u
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
variable {R S V W : Type u} [CommRing R] [CommRing S] {d : ℕ}

section
/-! I, §7.5. The order of each linear factor is read from the actual Taylor parameter. -/
open Pole
variable {K : Type u} [Field K] {x y : LaurentSeries K} {a b : ℤ} {m : ℕ}
open Polynomial
variable {z : Fin 3 → K} (c : Away z (LaurentSeries K))
open Coordinate (taylorMap taylor_inj reciprocal_relation)
variable {a₀ b₀ : K} {φ ψ : K[X] →+* LaurentSeries K}

theorem taylor_regular (a : K) (p : K[X]) : InSeries (taylorMap a p) :=
  ⟨atPoint a p,rfl⟩

theorem taylor_unit {p : K[X]} (v : eval a₀ p ≠ 0) : HasOrder (taylorMap a₀ p) 0 := by
  apply HasOrder.unit
  rw [PowerSeries.isUnit_iff_constantCoeff,Completion.atPoint_zero]
  exact v.isUnit

theorem taylor_linear (a : K) : HasOrder (taylorMap a (X-C a)) 1 := by
  rw [taylorMap,RingHom.comp_apply,atPoint_parameter]
  have h := order_param K 1
  rw [zpow_one] at h
  exact h

theorem taylor_linear_at (inj : Function.Injective z) (j i : Fin 3) :
    HasOrder (taylorMap (z j) (X-C (z i))) (if i = j then 1 else 0) := by
  split
  · rename_i h;subst i;exact taylor_linear _
  rename_i h
  exact taylor_unit (by simpa [sub_eq_zero] using inj.ne (Ne.symm h))

theorem taylor_parameter : HasOrder (taylorMap (0:K) X) 1 := by
  simpa using taylor_linear (0:K)
end

section
/-! I, §7.5. A finite linear factor has order minus one at infinity and a simple zero in the opposite chart. -/
open Pole
variable {K : Type u} [Field K] {x y : LaurentSeries K} {a b : ℤ} {m : ℕ}
open Polynomial
variable {z : Fin 3 → K} (c : Away z (LaurentSeries K))
open Coordinate (taylorMap taylor_inj reciprocal_relation)
variable {a₀ b₀ : K} {φ ψ : K[X] →+* LaurentSeries K}

theorem reciprocal_linear (w : LineCover.Reciprocal φ ψ) (b : K) (hb : b ≠ 0) :
    ψ (X-C b⁻¹) = -φ (C b⁻¹) * φ (X-C b) / φ X := by
  have e : ψ (C b⁻¹) = φ (C b⁻¹) := DFunLike.congr_fun w.constants _
  have u : φ (C b⁻¹) * φ (C b) = 1 := by rw [← map_mul,← map_mul,inv_mul_cancel₀ hb,map_one,map_one]
  apply (eq_div_iff w.unit.ne_zero).mpr
  rw [map_sub,e,map_sub,sub_mul,mul_comm _ (φ X),w.inverse]
  linear_combination -u

theorem reciprocal_order (w : LineCover.Reciprocal (taylorMap a₀) ψ)
    (hb : b₀ ≠ 0) (p : HasOrder (taylorMap a₀ X) a)
    (q : HasOrder (taylorMap a₀ (X-C b₀)) b) :
    HasOrder (ψ (X-C b₀⁻¹)) (b-a) := by
  have u : HasOrder (taylorMap a₀ (C b₀⁻¹)) 0 :=
    taylor_unit (by simp [hb])
  rw [reciprocal_linear w _ hb]
  simpa only [zero_add] using (u.neg.mul q).div p

theorem last_linear (b : K) (h : b ≠ 0) :
    HasOrder (reverseMap K one_ne_zero (X-C b)) (-1) := by
  have a : HasOrder (taylorMap (0:K) (X-C b⁻¹)) 0 :=
    taylor_unit (by simp [h])
  simpa only [inv_inv,zero_sub] using
    reciprocal_order (reciprocal_relation K) (inv_ne_zero h) taylor_parameter a
end

section
/-! I, §7.5. At a nonzero finite point polynomials in the reciprocal are regular. At infinity the reciprocal is the local parameter. -/
open Pole
variable {K : Type u} [Field K] {x y : LaurentSeries K} {a b : ℤ} {m : ℕ}
open Polynomial
variable {z : Fin 3 → K} (c : Away z (LaurentSeries K))
open Coordinate (taylorMap taylor_inj reciprocal_relation)
variable {a₀ b₀ : K} {φ ψ : K[X] →+* LaurentSeries K}
variable (h : IsUnit (c.φ X))

theorem Away.partner (inj : Function.Injective c.φ) :
    LineCover.Reciprocal c.φ (c.rev h) := by
  refine ⟨inj,c.rev_C h,?_⟩
  rw [c.rev_X]
  exact h.unit.mul_inv

theorem Away.taylor_partner (e : c.φ = taylorMap a₀) :
    LineCover.Reciprocal (taylorMap a₀) (c.rev h) :=
  e ▸ c.partner h (by rw [e]; exact taylor_inj _)

theorem Away.last_partner (e : c.φ = reverseMap K one_ne_zero) :
    c.rev h = taylorMap (0:K) := by
  have t := reciprocal_relation K
  have q : LineCover.Reciprocal (reverseMap K one_ne_zero) (c.rev h) :=
    e ▸ c.partner h (by rw [e]; exact t.other)
  apply Polynomial.ringHom_ext
  · intro r
    exact DFunLike.congr_fun (q.constants.trans t.constants) r
  exact q.unit.mul_left_cancel (q.inverse.trans t.symm.inverse.symm)

theorem reverse_regular (w : LineCover.Reciprocal (taylorMap a₀) ψ)
    (n : a₀ ≠ 0) :
    HasOrder (ψ X) 0 ∧ (∀ p, InSeries (ψ p)) := by
  have r : HasOrder (taylorMap a₀ X) 0 := taylor_unit (by simp [n])
  have q : HasOrder (ψ X) 0 := by
    rw [show ψ X = (taylorMap a₀ X)⁻¹ from inv_eq_of_mul_eq_one_right w.inverse |>.symm]
    simpa only [neg_zero] using r.inv
  refine ⟨q,fun p => ?_⟩
  rw [← w.symm.reflect (le_refl p.natDegree)]
  exact (taylor_regular _ _).mul ((q.pow _).integral (by simp))
end

section
/-! I, §7.5. The same correction vanishes on both initial branches and attains prescribed contact on both opposite branches. -/
open Pole
variable {K : Type u} [Field K] {x y : LaurentSeries K} {a b : ℤ} {m : ℕ}
open Polynomial
variable {z : Fin 3 → K} (c : Away z (LaurentSeries K))
open Coordinate (taylorMap taylor_inj reciprocal_relation)
variable {a₀ b₀ : K} {φ ψ : K[X] →+* LaurentSeries K}
variable (h : IsUnit (c.φ X))
variable {u v : Fin 3 → ℤ} {N l : ℕ} (p : PivotPolys z u v N l)

theorem PivotPolys.left_vanish (i : Fin 3)
    (e : ∀ f, InSeries (ψ f)) (d : HasOrder (ψ (X-C (z i)⁻¹)) 1) :
    OrderBound (ψ p.other) (if i = 1 then 0 else 1) := by
  split
  · exact (e _).bound
  rename_i n
  apply OrderBound.of_dvd ψ e d.bound
  apply dvd_trans _ p.left
  rcases (show i = 0 ∨ i = 2 by omega) with rfl | rfl
  · exact dvd_mul_right _ _
  exact dvd_mul_left _ _

theorem PivotPolys.right_vanish {q : K[X]}
    (e : ∀ f, InSeries (ψ f)) (d : HasOrder (ψ q) 1)
    (b : q ∣ rightZeros z) :
    OrderBound (ψ (1 + reflect N p.entry * p.other)) l := by
  have t : OrderBound (ψ (q^l)) l := by
    rw [map_pow]
    simpa only [mul_one] using (d.pow l).bound
  exact OrderBound.of_dvd ψ e t ((pow_dvd_pow_of_dvd b l).trans p.cancellation)
end

section
/-! I, §7.5. The explicit determinant-one matrix meets the four order bounds at every finite end. -/
open Pole
variable {K : Type u} [Field K] {x y : LaurentSeries K} {a b : ℤ} {m : ℕ}
open Polynomial
variable {z : Fin 3 → K} (c : Away z (LaurentSeries K))
open Coordinate (taylorMap taylor_inj reciprocal_relation)
variable {a₀ b₀ : K} {φ ψ : K[X] →+* LaurentSeries K}
variable (h : IsUnit (c.φ X))
variable {u v : Fin 3 → ℤ} {N l : ℕ} (p : PivotPolys z u v N l)

theorem PivotPolys.finite_orders (nz : ∀ i, z i ≠ 0) (inj : Function.Injective z)
    (i : Fin 3) (e : c.φ = taylorMap (z i)) :
    PivotOrders (c.prod u) (p.lower c) (p.upper c h)
      (u i) (v i) (-v i + if i = 1 then 0 else 1) (FourShifts.required l i) := by
  have g := c.taylor_partner h e
  obtain ⟨a,b⟩ := reverse_regular g (nz i)
  have t : HasOrder (taylorMap (z i) X) 0 := taylor_unit (by simp [nz i])
  have d : HasOrder (c.rev h (X-C (z i)⁻¹)) 1 := by
    simpa only [sub_zero] using reciprocal_order g (nz i) t (taylor_linear _)
  have w := c.finite_order i (by rw [e];exact taylor_linear_at inj i)
  refine ⟨w u,?_,?_,?_⟩
  · rw [lower,e]
    simpa only [add_zero] using (w v).bound.mul (taylor_regular (z i) p.entry).bound
  · rw [upper,Units.val_inv_eq_inv_val]
    have t := p.left_vanish i b d
    simpa only [mul_zero,zero_add] using (w v).inv.bound.mul ((a.pow N).bound.mul t)
  rw [p.residual,FourShifts.required]
  split
  · rename_i s
    subst i
    exact p.right_vanish b d (dvd_mul_left _ _)
  simpa only [Nat.cast_zero] using (b (1 + reflect N p.entry * p.other)).bound
end

section
/-! I, §7.5. At the remaining end polynomial degree supplies exactly the marked shift. -/
open Pole
variable {K : Type u} [Field K] {x y : LaurentSeries K} {a b : ℤ} {m : ℕ}
open Polynomial
variable {z : Fin 3 → K} (c : Away z (LaurentSeries K))
open Coordinate (taylorMap taylor_inj reciprocal_relation)
variable {a₀ b₀ : K} {φ ψ : K[X] →+* LaurentSeries K}
variable (h : IsUnit (c.φ X))
variable {u v : Fin 3 → ℤ} {N l : ℕ} (p : PivotPolys z u v N l)

theorem PivotPolys.last_orders (nz : ∀ i, z i ≠ 0) (e : c.φ = reverseMap K one_ne_zero) :
    let d := -(∑ i, v i) - (N:ℤ)
    PivotOrders (c.prod u) (p.lower c) (p.upper c h)
      (-(∑ i, u i)) d (-d) l := by
  intro d
  have g := reciprocal_relation K
  have w := c.last_order (by rw [e]; intro i; exact last_linear _ (nz i))
  have r := c.last_partner h e
  have t : HasOrder (reverseMap K one_ne_zero X) (-1) := by
    rw [show reverseMap K one_ne_zero X = (taylorMap (0:K) X)⁻¹ from
      (inv_eq_of_mul_eq_one_right g.inverse).symm]
    exact taylor_parameter.inv
  refine ⟨w u,?_,?_,?_⟩
  · rw [lower,e,← g.symm.reflect p.marked.degree.le]
    have z₀ := taylor_regular (0:K) (reflect N p.entry)
    simpa only [d,mul_neg,mul_one,zero_add,sub_eq_add_neg] using
      (w v).bound.mul (z₀.bound.mul (t.pow N).bound)
  · rw [upper,Units.val_inv_eq_inv_val,r]
    have y := taylor_regular (0:K) p.other
    have t := (w v).inv.bound.mul ((taylor_parameter.pow N).bound.mul y.bound)
    convert t using 1
    dsimp [d]
    omega
  rw [p.residual,r]
  exact p.right_vanish (taylor_regular 0) taylor_parameter (dvd_mul_right _ _)
end

section
/-! I, §7.5. The prescribed rank-two matrix is integral after evaluation and normalization at the four chosen ends. -/
open Polynomial Pole
open Coordinate (taylorMap)
variable {K : Type u} [Field K] {z : Fin 3 → K} {f : FourShifts} {N r : ℕ}
    (p : PivotPolys z f.uFin f.vFin N (f.precision r))
    (c : Away z R) (h : IsUnit (c.φ X)) (g : R →+* LaurentSeries K)
    {a b d₀ e : ℤ}

theorem extend_trans {T : Type u} [CommRing T]
    (m : S →+* T) (n : R →+* S) (a : Two R) :
    extendPair (m.comp n) a = extendPair m (extendPair n a) := by
  apply (std T).ext
  intro i
  simp only [extendPair_std]
  rfl

theorem integral_finite (nz : ∀ i, z i ≠ 0) (inj : Function.Injective z)
    (i : Fin 3) (t : (c.map g).φ = taylorMap (z i))
    (s₁ : (f.finite i).a = a-d₀) (s₂ : (f.finite i).b = b-d₀)
    (s₃ : e = a+b-d₀) :
    IntegralPair (normalized (extendPair ((ramify K (f.finite i).pos.ne').comp g)
      (p.matrix c h)) a b d₀ e) := by
  rw [extend_trans,p.map_matrix]
  have w := p.finite_orders (c.map g) (h.map g) nz inj i t
  exact w.integral _ (f.finite_bounds r i) s₁ s₂ s₃

theorem integral_last (nz : ∀ i, z i ≠ 0) (t : (c.map g).φ = reverseMap K one_ne_zero)
    (q : f.Fits r N)
    (s₁ : (f.last.shift r).a = a-d₀) (s₂ : (f.last.shift r).b = b-d₀)
    (s₃ : e = a+b-d₀) :
    IntegralPair (normalized (extendPair ((ramify K f.last.pos.ne').comp g)
      (p.matrix c h)) a b d₀ e) := by
  rw [extend_trans,p.map_matrix]
  have w := p.last_orders (c.map g) (h.map g) nz t
  exact w.integral _ q.last_bounds s₁ s₂ s₃
end

end
end EPI.FastChain.Coarse
