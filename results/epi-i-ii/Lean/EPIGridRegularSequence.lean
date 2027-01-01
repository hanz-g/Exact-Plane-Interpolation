import EPIPuncturedDescent

/-! The two coordinate products cut a finite grid, including in infinitesimal families. -/
namespace EPI.Incidence.Coble.Hartogs
noncomputable section
set_option autoImplicit false
open Bridge Smoothing EPIOneMarkedRees MvPolynomial EPIShared.ActualAtSitesMatrix
variable {R : Type*} [CommRing R] {x y : R}

theorem axis_regular (i : Fin 2) (a : R) :
    IsLeftRegular (X i - C a : Bin R) := by
  let φ := atPoint (fun _ : Fin 2 => a)
  have ei : (atPoint (fun _ => -a)).comp φ = RingHom.id _ := by
    ext <;> simp [φ,atPoint_C,atPoint_X]
  have inj : Function.Injective φ :=
    Function.LeftInverse.injective (g := atPoint (fun _ => -a))
      (fun f => DFunLike.congr_fun ei f)
  intro f g e
  apply inj
  have u : φ (X i - C a) = X i := by
    unfold φ
    rw [map_sub,atPoint_X,atPoint_C,add_sub_cancel_right]
  replace e := congrArg φ e
  dsimp only at e
  rw [map_mul,map_mul,u] at e
  exact (show IsRegular (X i : Bin R) from MvPolynomial.isRegular_X).left e

def readAxis (a : R) : Bin R →+* Bin R :=
  eval₂Hom C ![C a, X 1]

theorem axis_sub (a : R) (f : Bin R) : X 0 - C a ∣ f - readAxis a f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [readAxis]
  | add p q hp hq => rw [map_add,add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p j h =>
    have t : X 0 - C a ∣ X j - readAxis a (X j) := by
      fin_cases j <;> simp [readAxis]
    rw [map_mul,show p * X j - readAxis a p * readAxis a (X j) =
      (p - readAxis a p) * X j + readAxis a p * (X j - readAxis a (X j)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right t _)

theorem axes (a b : R) : Saturated (X 0 - C a : Bin R) (X 1 - C b) := by
  rintro f ⟨g,e⟩
  have u := congrArg (readAxis a) e
  have v : (X 1 - C b : Bin R) * readAxis a f = (X 1 - C b) * 0 := by
    simpa [readAxis] using u
  have t := axis_sub a f
  rwa [(axis_regular 1 b v),sub_zero] at t


variable {ι : Type*}
def strip (i : Fin 2) (p : ι → R) (s : Finset ι) : Bin R :=
  ∏ l ∈ s, (X i - C (p l))

theorem strip_regular (i : Fin 2) (p : ι → R) (s : Finset ι) :
    IsLeftRegular (strip i p s) := by
  classical
  unfold strip
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; intro a b h; simpa using h
  | @insert a s h ih =>
    rw [Finset.prod_insert h]
    exact (axis_regular _ _).mul ih

theorem grid (p q : ι → R) (s t : Finset ι) :
    Saturated (strip 0 p s) (strip 1 q t) := by
  classical
  have col (a : R) : Saturated (X 0 - C a : Bin R) (strip 1 q t) := by
    unfold strip
    induction t using Finset.induction_on with
    | empty => intro z e; simpa using e
    | @insert b t h ih =>
      rw [Finset.prod_insert h]
      exact (axes _ _).mul_right ih
  unfold strip
  induction s using Finset.induction_on with
  | empty => intro z _; simp
  | @insert a s h ih =>
    rw [Finset.prod_insert h]
    exact (col _).mul_left ih (axis_regular 0 _)

end
end EPI.Incidence.Coble.Hartogs
