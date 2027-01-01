import EPIActualSurfaceJetRows
import EPI.SeamBlowBaseOver

/-! Detect coefficient reduction on the actual central fibre. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPI.Incidence.Marked hiding X
open EPIPaperI.CriticalProjectiveX0WeightFrame
open ProjectiveMarks RadialChart BlowCenter BlowBase TwoWeights Bridge ReesChange
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {W : Ten → Fin 2 → R}
variable {j : Ten} {n : ℕ}

def radialRead (L : ProjectiveMarks.Window W j) (i : Fin 2) : Bin R →+* RingOf L i :=
  (restrictRing L i).comp (radial (W j) i)

theorem radial_inj (v : Fin 2 → R) (i : Fin 2) : Function.Injective (radial v i) := by
  intro F G h
  apply (RadialChart.shift v).injective
  apply MvPolynomial.ext
  intro b
  change (Smoothing.atPoint v F).coeff b = (Smoothing.atPoint v G).coeff b
  rw [← polar_coeff i,← polar_coeff i (Smoothing.atPoint v G)]
  exact congrArg (fun p : Bin R => p.coeff (polarSlot i b)) h

theorem radialRead_inj [IsDomain R] (L : ProjectiveMarks.Window W j) (i : Fin 2) :
    Function.Injective (radialRead L i) := by
  have hx : filterPoly L i ≠ 0 := by
    intro h
    have e := ExceptionalLine.mask_one L i
    rw [h,map_zero] at e
    exact zero_ne_one e
  exact (inject (isRegular_iff_ne_zero.mpr hx).left (RingOf L i)).comp (radial_inj (W j) i)

theorem entry_test (d : Separated W) (L : ProjectiveMarks.Window W j) (i : Fin 2) :
    entry d L i ≫ down W = affineTest (radialRead L i) :=
  (entry_down d L i).trans (test_comp _ _)

theorem test_change (σ : R →+* S) {T : Type u} [CommRing T] (z : Bin S →+* T) :
    affineTest z ≫ planeMap σ = affineTest (z.comp (MvPolynomial.map σ)) := by
  rw [affineTest,Category.assoc]
  have e : front S ≫ planeMap σ = affineTest (MvPolynomial.map σ) :=
    PlaneBase.chart σ (0 : Fin 3)
  rw [e]
  exact test_comp _ _

theorem transfer_test (σ : R →+* S) (d : Separated W)
    (L : ProjectiveMarks.Window (PlaneBase.change σ W) j) (i : Fin 2) :
    (entry (PlaneBase.apart σ d) L i ≫ transfer σ d) ≫ down W =
      affineTest ((radialRead L i).comp (MvPolynomial.map σ)) := by
  rw [Category.assoc,← (over_plane σ d).w,← Category.assoc,entry_test,test_change]

end
end EPI.Incidence.Coble.Hartogs
