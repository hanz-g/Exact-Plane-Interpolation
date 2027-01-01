import EPIEllipticTorusTaylor

/-! The genuine, unshifted Taylor germ is a linear function of the Fourier coefficients. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K]

open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)

open PowerSeries Module
variable {D : Coble.Div} {A : Powers} {z : ℚ}

variable {n o : ℕ} {l : ℕ → ℤ}
open scoped LaurentSeries
open EPI.Incidence.Coble.SmoothingWithArcs

theorem characterCoeff {S : Type*} [Field S] [CharZero S] {N : ℤ} {P : Sˣ} {ξ : S}
    (c : ℤ → ℤ → S) (y : ℤ × ℕ) (i k : ℕ) :
    coeff k (coeff i (fourierMode N P ξ c y)) =
      (P.val ^ (y.1+N) * c y.1 y.2 * (((y.1+N:ℤ):S)^k/k.factorial)) * jet ξ y.2 i := by
  rw [mode_row,coeff_mul_C,coeff_C_mul,waveCoeff]

variable [CharZero K] (s : Torus K D)

def Torus.localMap (b : Balanced n (n-2*(numbers D).x) l) (p : 0 < n)
    (U : Submodule (LaurentSeries K) (ℤ → ℤ → LaurentSeries K))
    (h : ∀ x : U, s.Recurs n x.val) :
    U →ₗ[LaurentSeries K] (Fin (n+1) → PowerSeries (LaurentSeries K)) where
  toFun x i := coeff i (s.germ n x.val)
  map_add' x y := by
    funext i
    apply PowerSeries.ext
    intro k
    have f (t : U) :=
      s.represents b p (c:=t.val) (h t) i (Nat.le_of_lt_succ i.isLt) k
    rw [Pi.add_apply,map_add]
    apply (f (x+y)).unique
    apply ((f x).add (f y)).congr_fun
    intro u
    simp only [characterCoeff,Submodule.coe_add,Pi.add_apply]
    ring
  map_smul' a x := by
    funext i
    apply PowerSeries.ext
    intro k
    have f (t : U) :=
      s.represents b p (c:=t.val) (h t) i (Nat.le_of_lt_succ i.isLt) k
    rw [Pi.smul_apply,RingHom.id_apply,coeff_smul,smul_eq_mul]
    apply (f (a • x)).unique
    apply ((f x).mul_left a).congr_fun
    intro u
    simp only [characterCoeff,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
    ring

def Torus.evaluate (b : Balanced n (n-2*(numbers D).x) l) (p : 0 < n)
    (A : Powers) (z : ℚ) (o : ℕ) :
    s.space A z n o →ₗ[LaurentSeries K] (Fin (n+1) → PowerSeries (LaurentSeries K)) :=
  s.localMap b p _ (fun t => t.property.1)

end
end EPI.Elliptic
