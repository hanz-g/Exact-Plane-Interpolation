import EPI.SeamAssemble

/-! The assembled fast polynomial specializes to a power of the sextic times the initial line. In particular the generic section cannot vanish identically. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}

variable {w r g₀ g₁ : Levels → R K}

variable {G : Fin (m+1) → R K} {g' : Fin (m+1) → A}

variable {P₀ : K × K} {h : K}

open EPI.Incidence.Coble.Torsion
variable {L S : Type*} [Field L] [CommRing S] {π : Place S K L}
    {v' : Ten → L × L} {j' f' : R L} {P' : L × L} {h' : L}
    {W' G' : Fin (m+1) → R L}

theorem assemble_zero (j : R K) (W : Fin (m+1) → R K) :
    assemble j 0 W = W 0 * j ^ m := by
  rw [assemble,map_zero,eval_poly,sum_eq_single 0]
  · simp
  · intro i _ k
    rw [zero_pow (by simpa using k : i.val ≠ 0),mul_zero]
  exact fun k => (k (mem_univ _)).elim

theorem assemble_coeff (a : Coeff π j j') (t : ∀ i, Coeff π (W i) (W' i))
    (r : Related π h h') : Coeff π (assemble j h W) (assemble j' h' W') := by
  rw [assemble,assemble,eval_poly,eval_poly]
  let R := polynomialLink π
  have b (i) := R.mul (R.mul (t i) (R.pow a i.rev.val)) (R.pow (Coeff.constant r) i.val)
  intro k
  rw [coeff_sum,coeff_sum]
  exact Related.sum _ fun i _ => b i k

theorem assemble_ne (a : Coeff π j j') (t : ∀ i, Coeff π (W i) (W' i))
    (r : Related π 0 h') (z : j ≠ 0) (l : W 0 ≠ 0) :
    assemble j' h' W' ≠ 0 :=
  (assemble_coeff a t r).ne (by rw [assemble_zero];exact mul_ne_zero l (pow_ne_zero _ z))

theorem fast_effective {W' G' : Levels → R L} (a : Coeff π j j')
    (t : ∀ i, Coeff π (w i) (W' i)) (r : Related π 0 h') (z : j ≠ 0) (l : w 0 = X 0)
    (p : v' 0 = (0,0)) (u : j' ∈ sections v' J)
    (b : ∀ i, W' i ∈ sections v' (layer i.val 0)) (y : Family j' f' P' h' W' G')
    (d : shift P' j' = j' + C h' * f') :
    Effective (Function.update v' 0 P') fast := by
  have b₁ := assembled_section (m:=11) p u b y d
  norm_num only [show 1+2*11 = 23 from rfl,fast_layer] at b₁
  have c : w 0 ≠ 0 := by rw [l];exact X_ne_zero _
  have k := assemble_ne (m:=11) a t r z c
  exact ⟨by decide,_,b₁,k⟩

end
end EPI.Incidence.Coble.Seam
