import EPI.ImplicitChange

/-! Coefficient-free syntax for arbitrary rectangular systems, with a separate parameter. Evaluation commutes with change of rings and with correction of one digit. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
variable {n : ℕ} {u v : ι → K}

abbrev Expression (ι : Type*) := MvPolynomial (Option ι) ℤ

def coordinates (h : A) (x : ι → A) : Option ι → A
  | none => h
  | some i => x i

def atValue (h : A) (x : ι → A) : Expression ι →+* A :=
  MvPolynomial.eval₂Hom (Int.castRingHom A) (coordinates h x)

@[simp] theorem param (h : A) (x : ι → A) : atValue h x (MvPolynomial.X none) = h :=
  MvPolynomial.eval₂Hom_X' ..

@[simp] theorem input (h : A) (x : ι → A) (i : ι) :
    atValue h x (MvPolynomial.X (some i)) = x i := MvPolynomial.eval₂Hom_X' ..

@[simp] theorem number (h : A) (x : ι → A) (c : ℤ) :
    atValue h x (MvPolynomial.C c) = c := MvPolynomial.eval₂Hom_C ..

theorem evaluate_map (φ : A →+* B) (h : A) (x : ι → A) (P : Expression ι) :
    φ (atValue h x P) = atValue (φ h) (φ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add a b l t => rw [map_add,map_add,l,t,map_add]
  | mul_X a i l => cases i <;> simp [l]

theorem jet_int (a : ℤ) : (a : D K) = jet (a:K) 0 := by
  have h := map_intCast (algebraMap K (D K)) a
  exact h.symm

open PowerSeries

theorem change_eval (l : 0 < n) {x y : ι → PowerSeries K} {w : ι → D K}
    (t : ∀ i, Change n (x i) (y i) (w i)) (P : Expression ι) :
    Change n (atValue X x P) (atValue X y P) (atValue 0 w P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [number,number,number,jet_int]
    simpa only [map_intCast] using Change.fixed n (c : PowerSeries K)
  | add a b s t => rw [map_add,map_add,map_add];exact s.add t
  | mul_X a i h =>
    rw [map_mul,map_mul,map_mul]
    apply Change.mul l h
    cases i with
    | none =>
      rw [param,param,param]
      simpa only [constantCoeff_X,jet_zero] using Change.fixed n (X : PowerSeries K)
    | some j => rw [input,input,input];exact t j

end
end EPI.Incidence.Implicit
