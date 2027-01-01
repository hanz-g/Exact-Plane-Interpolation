import EPI.BridgeDualForms

/-! The residual quartic of the moving line, evaluated on actual infinitesimal solutions of the first four incidence equations. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}
variable {x : Point K} {e : FieldOfDefinition →+* K} {a b : K}

variable {l : EPI.Incidence.value Marked.system x = 0} {o : Marked.Open x}

open Module

variable {u v : D K} {dx : Point K} {f g : D (Bin K)}

variable {t : Point (D K)}

def movingU (t : Point (D K)) : D (Bin K) :=
  dc 16 * fixed (X 1^4) + dc (8*t 7) * fixed (X 0*X 1^3) +
    dc (4*t 6) * fixed (X 0^2*X 1^2) + dc (2*t 5) * fixed (X 0^3*X 1) +
    dc (t 4) * fixed (X 0^4)

theorem form_u (t : Point (D K)) : form 4 (movingU t) := by
  have h {P : Bin K} (v : D K) (i : P.IsHomogeneous 4) : form 4 (dc v * fixed P) :=
    (form_dc v).mul (form_fixed i)
  exact ((((h _ (isHomogeneous_X_pow _ _)).add
    (h _ ((isHomogeneous_X _ _).mul (isHomogeneous_X_pow _ _)))).add
    (h _ ((isHomogeneous_X_pow _ 2).mul (isHomogeneous_X_pow _ 2)))).add
    (h _ ((isHomogeneous_X_pow _ 3).mul (isHomogeneous_X _ _)))).add
    (h _ (isHomogeneous_X_pow _ _))

theorem origin_u (x dx : Point K) : origin K (movingU (vary x dx)) = U x := by
  simp only [movingU,map_add,map_mul,origin_dc,origin_fixed,TrivSqZeroExt.fst_mul,vary,jet_fst]
  simp only [show (16:D K).fst=(16:K) from rfl,show (8:D K).fst=(8:K) from rfl,
    show (4:D K).fst=(4:K) from rfl,show (2:D K).fst=(2:K) from rfl,U,map_ofNat]
  ring

theorem at_u (t : Point (D K)) (u : D K) :
    u * deval u (movingU t) = binaryY t u 1 := by
  simp [movingU,binaryY]
  ring

theorem unpaired_line (l : Unpaired t) (i : Fin 4) :
    Term.atPoint t (Y (anchor i)) = 0 := by
  have h := l (i.castAdd 18)
  fin_cases i <;> exact h

theorem u_zero (o : Marked.Open x) (l : Unpaired (vary x dx)) (i : Fin 4) :
    deval (contact (vary x dx) (i.castAdd 18)) (movingU (vary x dx)) = 0 := by
  have p : IsUnit (contact (vary x dx) (i.castAdd 18)) :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (o.nonzero _))
  have y := congrFun (evaluate (vary x dx) (anchor i)) 1
  change binaryY (vary x dx) (contact _ (i.castAdd 18)) 1 =
    Term.atPoint (vary x dx) (Y (anchor i)) at y
  rw [unpaired_line l,← at_u] at y
  exact p.mul_left_cancel (y.trans (mul_zero _).symm)

end
end EPI.Incidence.Coble.Bridge
