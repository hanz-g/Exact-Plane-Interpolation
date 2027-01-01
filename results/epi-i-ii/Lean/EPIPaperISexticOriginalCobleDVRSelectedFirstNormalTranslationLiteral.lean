import EPIPaperISexticOriginalCobleDVRSelectedFirstNormalTranslation
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj BiranII HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

theorem literal_original_selected_first_chart_recentered_equation_mod_tau_sq
    (i : Fin 10) (t : actualReesIndex (center (originalCobleDVRMarkedArc K v)))
    (s : Plane K) :
    let d := originalCobleDVRSelectedReesDenominator K v t s
    let b := originalCobleDVRReesAwayCoeff K v d
    let a := originalCobleDVRSelectedChartCoeff K v t s
    let q := Ideal.Quotient.mk (Ideal.span (Set.singleton ((a PowerSeries.X)^2)))
    let e := q (a PowerSeries.X)
    let c := q.comp (a.comp (PowerSeries.C : K →+* PowerSeries K))
    let x := fun j : Fin 2 => q (b (MvPolynomial.X j))
    let w := v i
    let f := MvPolynomial.eval₂Hom c x
    MvPolynomial.eval₂Hom c (fun j => x j-e*c (if j=0 then w.1 else w.2))
        (literalOriginalY0Equation K) =
      f (literalOriginalY0Equation K)-e*
        (f (MvPolynomial.pderiv 0 (literalOriginalY0Equation K))*c w.1+
          f (MvPolynomial.pderiv 1 (literalOriginalY0Equation K))*c w.2) := by
  have h := originalCobleDVRSelectedFirst_normal_translation K v i t s
  dsimp only at h ⊢
  rw [← originalCobleDVRMarkedArc_velocity K v i]
  exact h

end EPIPaperISexticProj.E0AlgebraicSpecialization
