import EPICobleActualNativeReesPolynomialRead
import Mathlib.Tactic.Ring

/-! The inverse polynomial coordinates of each of the two original one-mark
native degree-zero Rees charts. The algebra map remains the original
(K[x,y]) chart map; the reverse sends the polynomial variables to the
literal exceptional generator and the corresponding original ratio. -/
noncomputable section
namespace EPIOneMarkedRees.NativePolynomial

open EPIOneMarkedRees.Overlap EPIOneMarkedRees.IdealSections.Principal

universe u
variable {K : Type u} [Field K]

def chartRatio (p : K × K) (i : Fin 2) : NativeChart p i :=
  Fin.cases (motive := fun j : Fin 2 => NativeChart p j) (leftRatio p)
    (fun j => Fin.cases (motive := fun k : Fin 1 => NativeChart p k.succ)
      (rightRatio p) (fun k => Fin.elim0 k) j) i

private theorem chartRatio_zero (p : K × K) : chartRatio p 0 = leftRatio p := rfl

private theorem chartRatio_one (p : K × K) : chartRatio p 1 = rightRatio p := rfl

private abbrev radius (p : K × K) (i : Fin 2) :=
  nativeCoeff p i (markedGenerator p i)

private abbrev scalar (p : K × K) (i : Fin 2) : K →+* NativeChart p i :=
  (nativeCoeff p i).comp MvPolynomial.C

private def polyInputs (p : K × K) (i j : Fin 2) : NativeChart p i :=
  if j=0 then radius p i else chartRatio p i

def polynomialToChart (p : K × K) (i : Fin 2) : R K →+* NativeChart p i :=
  MvPolynomial.eval₂Hom (scalar p i) (polyInputs p i)

theorem polynomialToChart_constant (p : K × K) (i : Fin 2) (c : K) :
    polynomialToChart p i (MvPolynomial.C c) = nativeCoeff p i (MvPolynomial.C c) :=
  MvPolynomial.eval₂Hom_C _ _ c

theorem polynomialToChart_X₀ (p : K × K) (i : Fin 2) :
    polynomialToChart p i (MvPolynomial.X (0 : Fin 2)) =
      nativeCoeff p i (markedGenerator p i) :=
  (MvPolynomial.eval₂Hom_X' _ _ (0 : Fin 2)).trans (ite_eq_left rfl)

theorem polynomialToChart_X₁ (p : K × K) (i : Fin 2) :
    polynomialToChart p i (MvPolynomial.X (1 : Fin 2)) = chartRatio p i :=
  (MvPolynomial.eval₂Hom_X' _ _ (1 : Fin 2)).trans
    (ite_eq_right (by decide : (1 : Fin 2) ≠ 0))

theorem chartToPolynomial_ratio (p : K × K) (i : Fin 2) :
    chartToPolynomial p i (chartRatio p i) = MvPolynomial.X (1 : Fin 2) := by
  refine Fin.cases (motive := fun j : Fin 2 =>
    chartToPolynomial p j (chartRatio p j) = MvPolynomial.X (1 : Fin 2)) ?_ ?_ i
  · exact (congrArg (chartToPolynomial p 0) (chartRatio_zero p)).trans
      (chartToPolynomial_leftRatio p)
  · intro j
    have hj : j = 0 := (show ∀ k : Fin 1, k = 0 from by decide) j
    subst j
    exact (congrArg (chartToPolynomial p 1) (chartRatio_one p)).trans
      (chartToPolynomial_rightRatio p)

private theorem radius_ratio_read (p : K × K) (i j : Fin 2) :
    nativeCoeff p i (markedGenerator p j) =
      if j=i then radius p i else radius p i*chartRatio p i := by
  fin_cases i <;> fin_cases j
  · exact (ite_eq_left rfl).symm
  · change nativeCoeff p 0 (markedGenerator p 1) =
      (if (1 : Fin 2) = 0 then radius p 0 else radius p 0 * chartRatio p 0)
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), chartRatio_zero]
    exact left_native_v_eq_u_mul_ratio p
  · change nativeCoeff p 1 (markedGenerator p 0) =
      (if (0 : Fin 2) = 1 then radius p 1 else radius p 1 * chartRatio p 1)
    rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1), chartRatio_one]
    exact right_native_u_eq_v_mul_ratio p
  · exact (ite_eq_left rfl).symm

theorem chartToPolynomial_comp_reverse (p : K × K) (i : Fin 2) :
    (chartToPolynomial p i).comp (polynomialToChart p i) = RingHom.id (R K) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact (congrArg (chartToPolynomial p i) (polynomialToChart_constant p i c)).trans
      (chartToPolynomial_constant p i c)
  · intro j
    fin_cases j
    · exact (congrArg (chartToPolynomial p i) (polynomialToChart_X₀ p i)).trans
        ((chartToPolynomial_marked p i i).trans (ite_eq_left rfl))
    · exact (congrArg (chartToPolynomial p i) (polynomialToChart_X₁ p i)).trans
        (chartToPolynomial_ratio p i)

theorem polynomialToChart_forward_comp_coeff (p : K × K) (i : Fin 2) :
    ((polynomialToChart p i).comp (chartToPolynomial p i)).comp (nativeCoeff p i) =
      nativeCoeff p i := by
  let phi := nativeCoeff p i
  let g := polynomialToChart p i
  let f := chartToPolynomial p i
  apply MvPolynomial.ringHom_ext
  · intro c
    change g (f (phi (MvPolynomial.C c))) = phi (MvPolynomial.C c)
    exact (congrArg g (chartToPolynomial_constant p i c)).trans
      (polynomialToChart_constant p i c)
  · intro j
    change g (f (phi (MvPolynomial.X j))) = phi (MvPolynomial.X j)
    have hshift : phi (MvPolynomial.X j) =
        phi (MvPolynomial.C (markCoordinate p j)) + phi (markedGenerator p j) := by
      change phi (MvPolynomial.X j) =
        phi (MvPolynomial.C (markCoordinate p j)) +
          phi (MvPolynomial.X j - MvPolynomial.C (markCoordinate p j))
      rw [map_sub]
      ring
    have hu : g (MvPolynomial.X (0 : Fin 2)) = radius p i := polynomialToChart_X₀ p i
    have ht : g (MvPolynomial.X (1 : Fin 2)) = chartRatio p i := polynomialToChart_X₁ p i
    have hq : g (if j=i then (MvPolynomial.X (0 : Fin 2) : R K) else
        MvPolynomial.X (0 : Fin 2)*MvPolynomial.X (1 : Fin 2)) =
        phi (markedGenerator p j) := by
      rw [radius_ratio_read]
      by_cases hj : j=i
      · simp only [ite_eq_left hj, hu]
      · simp only [ite_eq_right hj, map_mul, hu, ht]
    exact (congrArg g (chartToPolynomial_variable p i j)).trans
      ((map_add g _ _).trans ((congrArg₂ (· + ·)
        (polynomialToChart_constant p i (markCoordinate p j)) hq).trans hshift.symm))

end EPIOneMarkedRees.NativePolynomial
