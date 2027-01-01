import EPIPaperISexticOriginalCobleDVRSelectedFirstRecenteredResidual
import EPIPaperISexticOriginalCobleDVRSelectedFirstNormalTranslationLiteral

/-! Bind the true selected first-chart residual and actual parameter-square
identity. The same two radial readbacks still identify the selected
variables. This proves the comparison before division by u². -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj BiranII HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev D (t : actualReesIndex (J K v)) (s : Plane K) :=
  originalCobleDVRSelectedReesDenominator K v t s
private abbrev B (t : actualReesIndex (J K v)) (s : Plane K) :=
  HomogeneousLocalization.Away (reesAlgebra.grade (J K v)) (D K v t s)
private abbrev cb (t : actualReesIndex (J K v)) (s : Plane K) :=
  originalCobleDVRSelectedChartCoeff K v t s
private abbrev c (t : actualReesIndex (J K v)) (s : Plane K) : K →+* B K v t s :=
  (cb K v t s).comp (PowerSeries.C : K →+* PowerSeries K)
private abbrev e (t : actualReesIndex (J K v)) (s : Plane K) :=
  cb K v t s PowerSeries.X

theorem originalCobleDVRSelectedFirst_recentered_residual_mod_tau_sq
    (i : Fin 10) (t : actualReesIndex (J K v)) (s : Plane K)
    (u a b : B K v t s)
    (ha : originalCobleDVRSelectedRecenteredCoordinate K v i t s 0 =
      c K v t s (originalCobleReesCenter K i).1+u*a)
    (hb : originalCobleDVRSelectedRecenteredCoordinate K v i t s 1 =
      c K v t s (originalCobleReesCenter K i).2+u*b) :
    let q := Ideal.Quotient.mk (Ideal.span (Set.singleton ((e K v t s)^2)))
    let f := MvPolynomial.eval₂Hom (q.comp (c K v t s))
      (fun j : Fin 2 => q (originalCobleDVRReesAwayCoeff K v (D K v t s) (MvPolynomial.X j)))
    ∃ w : B K v t s,
      let g := literalOriginalY0Quadratic (c K v t s (originalCobleReesCenter K i).1)
        (c K v t s (originalCobleReesCenter K i).2) a b+u*w
      q (u^2*g) =
        f (literalOriginalY0Equation K) - q (e K v t s) *
          (f (MvPolynomial.pderiv 0 (literalOriginalY0Equation K)) * q (c K v t s (v i).1) +
            f (MvPolynomial.pderiv 1 (literalOriginalY0Equation K)) * q (c K v t s (v i).2)) := by
  let q := Ideal.Quotient.mk (Ideal.span (Set.singleton ((e K v t s)^2)))
  let x := fun j : Fin 2 => q (originalCobleDVRReesAwayCoeff K v (D K v t s) (MvPolynomial.X j))
  let z := originalCobleDVRSelectedRecenteredCoordinate K v i t s
  let p := literalOriginalY0Equation K
  obtain ⟨w,hw⟩ := originalCobleDVRSelectedFirst_recentered_residual_factor K v i t s u a b ha hb
  refine ⟨w,?_⟩
  have hz : q ∘ z = fun j => x j-q (e K v t s) * (q.comp (c K v t s)) (if j=0 then (v i).1 else (v i).2) := by
    funext j
    let X : B K v t s := originalCobleDVRReesAwayCoeff K v (D K v t s) (MvPolynomial.X j)
    let Y : B K v t s := c K v t s (if j=0 then (v i).1 else (v i).2)
    let T : B K v t s := e K v t s
    change q (X-T*Y) = q X - q T*q Y
    exact (map_sub q X (T*Y)).trans (congrArg (fun z => q X-z) (map_mul q T Y))
  let f₂ : (Fin 2 → _) → (MvPolynomial (Fin 2) K →+* _) :=
    MvPolynomial.eval₂Hom (q.comp (c K v t s))
  have hEval : q (MvPolynomial.eval₂Hom (c K v t s) z p) =
      f₂ (fun j => x j-q (e K v t s) * (q.comp (c K v t s)) (if j=0 then (v i).1 else (v i).2)) p :=
    (RingHom.congr_fun (MvPolynomial.comp_eval₂Hom (c K v t s) z q) p).trans
      (congrArg (fun y => f₂ y p) hz)
  exact (congrArg q hw.symm).trans (hEval.trans
    (literal_original_selected_first_chart_recentered_equation_mod_tau_sq K v i t s))

end EPIPaperISexticProj.E0AlgebraicSpecialization
