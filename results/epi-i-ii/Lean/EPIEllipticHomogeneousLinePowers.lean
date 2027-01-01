import EPIEllipticHomogeneousLinearFactor

/-! A product of any two powers with prescribed total degree, evaluated before or after scalar extension. -/
namespace EPI.Elliptic.Homogeneous
noncomputable section
set_option autoImplicit false
open Finset
variable {S R : Type*} [CommRing S] [CommRing R] {n m : ℕ}


def extend (l r : S) {n : ℕ} (v : Fin (n+1) → S) : (t : ℕ) → Fin (n+t+1) → S
  | 0 => v
  | t+1 => attach l r (extend l r v t)

theorem form_extend (φ : S →+* R) (l r : S) (v : Fin (n+1) → S) (t : ℕ) (x y : R) :
    form φ (extend l r v t) x y = (φ l * x + φ r * y)^t * form φ v x y := by
  induction t with
  | zero => rw [extend,pow_zero,one_mul]
  | succ t ih => rw [extend,form_attach,ih,pow_succ',mul_assoc]

def term (l r b c w : S) (k : Fin (n+1)) : Fin (n+1) → S :=
  let v := extend l r (n:=0) (fun _ => w) k.val
  let u := extend b c v (n-k.val)
  have e : 0 + k.val + (n-k.val) = n := by omega
  (congrArg (fun m => Fin (m+1) → S) e).mp u

theorem form_transport (φ : S →+* R) (e : m = n) (v : Fin (m+1) → S) (x y : R) :
    form φ ((congrArg (fun t => Fin (t+1) → S) e).mp v) x y = form φ v x y := by
  subst n
  rfl

theorem form_term (φ : S →+* R) (l r b c w : S) (k : Fin (n+1)) (x y : R) :
    form φ (term l r b c w k) x y =
      φ w * (φ b * x + φ c * y)^(n-k.val) * (φ l * x + φ r * y)^k.val := by
  unfold term
  dsimp only
  rw [form_transport,form_extend,form_extend]
  have h : form φ (n:=0) (fun _ => w) x y = φ w := by simp [form]
  rw [h]
  ring
  omega

def changeBasis (l r b c : S) (v : Fin (n+1) → S) : Fin (n+1) → S :=
  ∑ i, term l r b c (v i) i

theorem form_change (φ : S →+* R) (l r b c : S) (v : Fin (n+1) → S) (x y : R) :
    form φ (changeBasis l r b c v) x y =
      form φ v (φ b * x + φ c * y) (φ l * x + φ r * y) := by
  rw [changeBasis,form_sum]
  exact Finset.sum_congr rfl fun i _ => form_term _ _ _ _ _ _ _ _ _

end
end EPI.Elliptic.Homogeneous
