import EPIEllipticScalarTwoProjections

/-! Homogeneous evaluation over any target ring, with the coefficient of X^(n-i)Y^i indexed by i. -/
namespace EPI.Elliptic.Homogeneous
noncomputable section
set_option autoImplicit false
open Finset
variable {S R : Type*} [CommRing S] [CommRing R] {n m : ℕ}


def form (φ : S →+* R) (v : Fin (n+1) → S) (x y : R) : R :=
  ∑ i, φ (v i) * x^(n-i.val) * y^i.val

theorem form_add (φ : S →+* R) (v w : Fin (n+1) → S) (x y : R) :
    form φ (v+w) x y = form φ v x y + form φ w x y := by
  simp [form,add_mul,Finset.sum_add_distrib]

theorem form_sum {ι : Type*} [Fintype ι] (φ : S →+* R)
    (v : ι → Fin (n+1) → S) (x y : R) :
    form φ (∑ i, v i) x y = ∑ i, form φ (v i) x y := by
  simp only [form,Finset.sum_apply,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem form_map {T : Type*} [CommRing T] (φ : S →+* R) (ψ : R →+* T)
    (v : Fin (n+1) → S) (x y : R) :
    ψ (form φ v x y) = form (ψ.comp φ) v (ψ x) (ψ y) := by
  simp [form]

theorem form_scale (φ : S →+* R) (v : Fin (n+1) → S) (c x y : R) :
    form φ v (c*x) (c*y) = c^n * form φ v x y := by
  rw [form,form,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow,mul_pow,show c^n = c^(n-i.val) * c^i.val from by
    rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]]
  ring

theorem form_reverse (φ : S →+* R) (v : Fin (n+1) → S) (x y : R) :
    form φ (fun i => v i.rev) x y = form φ v y x := by
  unfold form
  apply Fintype.sum_equiv (Fin.revPerm : Fin (n+1) ≃ Fin (n+1))
  intro i
  change φ (v i.rev) * x^(n-i.val) * y^i.val = φ (v i.rev) * y^(n-i.rev.val) * x^i.rev.val
  rw [show n-i.rev.val = i.val by rw [Fin.val_rev];omega,
    show i.rev.val = n-i.val by rw [Fin.val_rev];omega]
  ring

end
end EPI.Elliptic.Homogeneous
