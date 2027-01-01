import EPIPaperISexticOriginalCobleDVRShiftedRadialCoordinates
import EPIPaperISexticOriginalCobleDVRSelectedFirstResidualModuloTauSquare

/-! Discharge the two recentered-radius hypotheses on the exact moving
Coble chart. The auxiliary chart isomorphism changes only the proved
denominator equality s·(tT)=(st)T, and uses the actual section readback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj BiranII EPIOneMarkedRees HomogeneousLocalization
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev sep (i : Fin 10) := separator (originalCobleDVRMarkedArc K v) i
private abbrev idx (i : Fin 10) (c : K) := originalCobleDVRShiftedRadialIndex K v i c
private abbrev denom (i : Fin 10) (c : K) :=
  originalCobleDVRSelectedReesDenominator K v (idx K v i c) (sep K v i)
private abbrev B (i : Fin 10) (c : K) :=
  HomogeneousLocalization.Away (reesAlgebra.grade (J K v)) (denom K v i c)
private abbrev U (i : Fin 10) (c : K) := originalCobleDVRShiftedRadialOpen K v i c
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev β (i : Fin 10) (c : K) : Plane K →+* B K v i c :=
  originalCobleDVRReesAwayCoeff K v (denom K v i c)

private def denomSameChart (q : actualReesIndex (J K v)) (d : reesAlgebra (J K v))
    (h : d = actualReesMonomial (J K v) q) :
    HomogeneousLocalization.Away (reesAlgebra.grade (J K v)) d ≃+* actualReesChart (J K v) q := by
  subst d
  exact RingEquiv.refl _

private theorem denomSameChart_coeff (q : actualReesIndex (J K v)) (d : reesAlgebra (J K v))
    (h : d = actualReesMonomial (J K v) q) (a : Plane K) :
    denomSameChart K v q d h (originalCobleDVRReesAwayCoeff K v d a) =
      algebraMap (Plane K) (actualReesChart (J K v) q) a := by
  subst d
  rfl

def originalCobleDVRShiftedSelectedRingEquiv (i : Fin 10) (c : K) :
    B K v i c ≃+* Γ(Y K v,(U K v i c).val) :=
  (denomSameChart K v (originalCobleDVRShiftedRadialChartIndex K v i c) (denom K v i c)
    (original_coble_selected_denom_is_its_radius_index K v (idx K v i c) (sep K v i)
      (original_coble_DVR_actual_separator_nonzero K v i))).trans
    ((originalCobleDVRShiftedRadialSectionsIso K v i c).symm.commRingCatIsoToRingEquiv)

theorem originalCobleDVRShiftedSelectedRingEquiv_coeff (i : Fin 10) (c : K) (a : Plane K) :
    originalCobleDVRShiftedSelectedRingEquiv K v i c (β K v i c a) =
      originalCobleDVRShiftedRadialCoeff K v i c a := by
  let q := originalCobleDVRShiftedRadialChartIndex K v i c
  let E := (originalCobleDVRShiftedRadialSectionsIso K v i c).inv.hom
  exact congrArg E (denomSameChart_coeff K v q (denom K v i c)
    (original_coble_selected_denom_is_its_radius_index K v (idx K v i c) (sep K v i)
      (original_coble_DVR_actual_separator_nonzero K v i)) a)

abbrev originalCobleDVRShiftedSelectedNativeU (i : Fin 10) (c : K) : B K v i c :=
  (originalCobleDVRShiftedSelectedRingEquiv K v i c).symm (originalCobleDVRShiftedRadialU K v i c)

abbrev originalCobleDVRShiftedSelectedNativeAxis (i : Fin 10) (c : K) (j : Fin 2) : B K v i c :=
  (originalCobleDVRShiftedSelectedRingEquiv K v i c).symm (originalCobleDVRShiftedRadialAxisRatio K v i c j)

theorem originalCobleDVRShiftedSelected_recentered_coord (i : Fin 10) (c : K) (j : Fin 2) :
    originalCobleDVRSelectedRecenteredCoordinate K v i (idx K v i c) (sep K v i) j =
      β K v i c (MvPolynomial.C (PowerSeries.C (markCoordinate (originalCobleReesCenter K i) j))) +
        originalCobleDVRShiftedSelectedNativeU K v i c *
          originalCobleDVRShiftedSelectedNativeAxis K v i c j := by
  let E := originalCobleDVRShiftedSelectedRingEquiv K v i c
  let φ := originalCobleDVRShiftedRadialCoeff K v i c
  let T : Plane K := MvPolynomial.C (PowerSeries.X : PowerSeries K)
  let D : Plane K := MvPolynomial.C (PowerSeries.C (if j=0 then (v i).1 else (v i).2))
  let O : Plane K := MvPolynomial.C (PowerSeries.C (markCoordinate (originalCobleReesCenter K i) j))
  let L : Plane K := MvPolynomial.C (markCoordinate (originalCobleDVRMarkedArc K v i) j)
  let W : Plane K := MvPolynomial.X j
  let u := originalCobleDVRShiftedRadialU K v i c
  let a := originalCobleDVRShiftedRadialAxisRatio K v i c j
  have hL : L = O+T*D := by
    have hd : markCoordinate (originalCobleDVRMarkedArc K v i) j =
        PowerSeries.C (markCoordinate (originalCobleReesCenter K i) j) +
          PowerSeries.X * PowerSeries.C (if j=0 then (v i).1 else (v i).2) := by
      rcases ((show ∀ j : Fin 2, j=0 ∨ j=1 by decide) j) with rfl | rfl
      · change (PowerSeries.C (originalCobleOldRosterA K i) +
          PowerSeries.C (v i).1 * PowerSeries.X) = _
        exact congrArg (fun z => PowerSeries.C (originalCobleOldRosterA K i)+z) (mul_comm _ _)
      · change (PowerSeries.C (originalCobleOldRosterB K i) +
          PowerSeries.C (v i).2 * PowerSeries.X) = _
        exact congrArg (fun z => PowerSeries.C (originalCobleOldRosterB K i)+z) (mul_comm _ _)
    exact (congrArg MvPolynomial.C hd).trans
      ((map_add MvPolynomial.C _ _).trans (congrArg (fun z => O+z) (map_mul MvPolynomial.C _ _)))
  have hW : φ W = φ L+u*a := original_Coble_actual_moving_coordinate_readback K v i c j
  have hSub : φ W-φ T*φ D = φ O+u*a := by
    rw [hW,hL,map_add,map_mul]
    ring
  apply E.injective
  change E (β K v i c W-β K v i c T*β K v i c D) =
    E (β K v i c O+E.symm u*E.symm a)
  simp only [map_mul,map_add,E.apply_symm_apply]
  have hE (x : Plane K) : E (β K v i c x) = φ x :=
    originalCobleDVRShiftedSelectedRingEquiv_coeff K v i c x
  have eLeft := (map_sub E (β K v i c W) (β K v i c T*β K v i c D)).trans
    (congrArg (fun x => E (β K v i c W)-x) (map_mul E (β K v i c T) (β K v i c D)))
  exact eLeft.trans
    ((congrArg₂ (fun x y => x-y) (hE W) (congrArg₂ (· * ·) (hE T) (hE D))).trans
      (hSub.trans (congrArg (fun x => x+u*a) (hE O).symm)))

/-- Unconditional on arbitrary radial readbacks: this is the specific
shifted radial chart and the specific two ratios from the actual roster.
There is no assertion that the chosen velocity has been identified with
a global Čech frame yet. -/
theorem originalCobleDVRShiftedSelected_residual_mod_tau_sq (i : Fin 10) (c : K) :
    let t := idx K v i c
    let s := sep K v i
    let f₀ := originalCobleDVRReesAwayCoeff K v (denom K v i c)
    let σ := originalCobleDVRSelectedChartCoeff K v t s
    let q := Ideal.Quotient.mk (Ideal.span (Set.singleton ((σ PowerSeries.X)^2)))
    let f := MvPolynomial.eval₂Hom (q.comp (σ.comp (PowerSeries.C : K →+* PowerSeries K)))
      (fun j : Fin 2 => q (f₀ (MvPolynomial.X j)))
    ∃ g : B K v i c, q ((originalCobleDVRShiftedSelectedNativeU K v i c)^2*g) =
      f (literalOriginalY0Equation K) - q (σ PowerSeries.X) *
        (f (MvPolynomial.pderiv 0 (literalOriginalY0Equation K))*q (σ (PowerSeries.C (v i).1))+
         f (MvPolynomial.pderiv 1 (literalOriginalY0Equation K))*q (σ (PowerSeries.C (v i).2))) := by
  obtain ⟨w,hw⟩ := originalCobleDVRSelectedFirst_recentered_residual_mod_tau_sq K v i
    (idx K v i c) (sep K v i) (originalCobleDVRShiftedSelectedNativeU K v i c)
    (originalCobleDVRShiftedSelectedNativeAxis K v i c 0)
    (originalCobleDVRShiftedSelectedNativeAxis K v i c 1)
    (originalCobleDVRShiftedSelected_recentered_coord K v i c 0)
    (originalCobleDVRShiftedSelected_recentered_coord K v i c 1)
  exact ⟨_,hw⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
