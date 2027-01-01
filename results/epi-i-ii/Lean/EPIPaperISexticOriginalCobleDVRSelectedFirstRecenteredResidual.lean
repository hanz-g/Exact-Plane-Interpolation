import EPIPaperISexticOriginalCobleDVRSelectedReesOpening
import EPIPaperISexticOriginalCobleReesCenterTaylorData
import EPIPaperISexticOriginalCubicFactorAlgebra

/-! A candidate true lift of the old residual is obtained by dividing the
recentered equation on the actual first Rees chart by the square of its
actual normalized radial equation. The two displayed radial-coordinate
relations are separate inputs from the selected marked affine chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj BiranII HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open OriginalCubicFactorAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev d (t : actualReesIndex (J K v)) (s : Plane K) :=
  originalCobleDVRSelectedReesDenominator K v t s
private abbrev B (t : actualReesIndex (J K v)) (s : Plane K) :=
  HomogeneousLocalization.Away (reesAlgebra.grade (J K v)) (d K v t s)
private abbrev cb (t : actualReesIndex (J K v)) (s : Plane K) :=
  originalCobleDVRSelectedChartCoeff K v t s
private abbrev c (t : actualReesIndex (J K v)) (s : Plane K) : K →+* B K v t s :=
  (cb K v t s).comp (PowerSeries.C : K →+* PowerSeries K)
private abbrev removedVelocity (i : Fin 10) (j : Fin 2) : K :=
  if j=0 then (v i).1 else (v i).2

/-- The literal two plane coordinates with the actual ordered arc velocity
removed, as elements of the genuine selected first-Rees ring. -/
def originalCobleDVRSelectedRecenteredCoordinate
    (i : Fin 10) (t : actualReesIndex (J K v)) (s : Plane K) (j : Fin 2) : B K v t s :=
  originalCobleDVRReesAwayCoeff K v (d K v t s) (MvPolynomial.X j) -
    cb K v t s PowerSeries.X * c K v t s (removedVelocity K v i j)

/-- The old translated quadratic is literally the leading radial coefficient
of the recentered section at the same chart, once the actual radial-coordinate
readbacks are supplied. No choice of a model for the homogeneous localization. -/
theorem originalCobleDVRSelectedFirst_recentered_residual_factor
    (i : Fin 10) (t : actualReesIndex (J K v)) (s : Plane K)
    (u a b : B K v t s)
    (ha : originalCobleDVRSelectedRecenteredCoordinate K v i t s 0 =
      c K v t s (originalCobleReesCenter K i).1 + u*a)
    (hb : originalCobleDVRSelectedRecenteredCoordinate K v i t s 1 =
      c K v t s (originalCobleReesCenter K i).2 + u*b) :
    ∃ w : B K v t s,
      MvPolynomial.eval₂Hom (c K v t s) (originalCobleDVRSelectedRecenteredCoordinate K v i t s)
          (literalOriginalY0Equation K) =
        u^2 * (literalOriginalY0Quadratic (c K v t s (originalCobleReesCenter K i).1)
          (c K v t s (originalCobleReesCenter K i).2) a b+u*w) := by
  let p := originalCobleReesCenter K i
  let f := MvPolynomial.eval₂Hom (c K v t s)
    (originalCobleDVRSelectedRecenteredCoordinate K v i t s)
  have hF := literalOriginalY0Equation_map K f
  have h₀ : f (MvPolynomial.X (0 : Fin 2)) = c K v t s p.1+u*a :=
    (MvPolynomial.eval₂Hom_X' _ _ _).trans ha
  have h₁ : f (MvPolynomial.X (1 : Fin 2)) = c K v t s p.2+u*b :=
    (MvPolynomial.eval₂Hom_X' _ _ _).trans hb
  rw [h₀,h₁] at hF
  have h0 := low_coefficients_zero_map (c K v t s) p.1 p.2
    (originalCobleReesCenter_taylor_data K i)
  obtain ⟨w,hw⟩ := translated_sextic_factor (c K v t s p.1) (c K v t s p.2) u a b h0
  exact ⟨w,hF.trans hw⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
