import EPIPaperISexticOriginalCobleDVRShiftedRadialResidualOnSections

/-! The actual first moving chart and the equation F and all directional
terms on it are pullbacks of the literal original affine-plane polynomials:
the single native map comes from the genuine first relative plane projection. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center separator)
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIOneMarkedRees HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev t := originalCobleDVRShiftedRadialIndex K v
private abbrev s (i : Fin 10) := separator (originalCobleDVRMarkedArc K v) i
private abbrev d (i : Fin 10) (c : K) :=
  originalCobleDVRSelectedReesDenominator K v (t K v i c) (s K v i)
private abbrev hd (i : Fin 10) (c : K) :=
  originalCobleDVRSelectedReesDenominator_degree K v (t K v i c) (s K v i)
private abbrev β (i : Fin 10) (c : K) := originalCobleDVRReesAwayCoeff K v (d K v i c)
private abbrev U := originalCobleDVRShiftedRadialOpen K v
private abbrev E (i : Fin 10) (c : K) := originalCobleDVRSelectedSectionsEquiv K v
  (t K v i c) (s K v i) (U K v i c) rfl
private abbrev liftPolynomial :=
  MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K)

theorem originalCobleDVRShiftedRadialSectionEval_is_native_pullback (i : Fin 10) (c : K)
    (p : Poly₂ K) :
    E K v i c (originalCobleDVRShiftedRadialSectionEval K v i c p) =
      β K v i c (liftPolynomial K p) := by
  let E₀ := E K v i c
  let L := liftPolynomial K
  let φ := β K v i c
  let k := (originalCobleDVRSelectedChartCoeff K v (t K v i c) (s K v i)).comp
    (PowerSeries.C : K →+* PowerSeries K)
  let z : Fin 2 → Away (reesAlgebra.grade (J K v)) (d K v i c) := fun j => φ (MvPolynomial.X j)
  let f := MvPolynomial.eval₂Hom k z
  change E₀ (E₀.symm (f p)) = φ (L p)
  have h : f = φ.comp L := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change f (MvPolynomial.C a) = φ (L (MvPolynomial.C a))
      rw [MvPolynomial.map_C]
      exact MvPolynomial.eval₂Hom_C _ _ _
    · intro j
      change f (MvPolynomial.X j) = φ (L (MvPolynomial.X j))
      rw [MvPolynomial.map_X]
      exact MvPolynomial.eval₂Hom_X' _ _ _
  exact (E₀.apply_symm_apply _).trans (RingHom.congr_fun h p)

theorem originalCobleDVRShiftedRadialNativeChart_true_plane (i : Fin 10) (c : K) :
    recoveredCobleDVRNativeSelectedChart K v (d K v i c) (hd K v i c) ≫
        originalCobleDVRFirstProjection K v =
      Spec.map (CommRingCat.ofHom (β K v i c)) ≫ originalCobleDVRPlaneParameterization K := by
  let G := reesAlgebra.grade (J K v)
  let a := Proj.awayι G (d K v i c) (hd K v i c) Nat.zero_lt_one
  let j := originalCobleDVRFirstLeft K v
  let π := originalCobleDVRFirstProjection K v
  let b := originalCobleDVRLeftProjection K v
  let z := originalCobleDVRPlaneParameterization K
  have h0 : (reesAlgebra.gradeZeroEquiv (J K v)).toRingHom = algebraMap (Plane K) (G 0) :=
    RingHom.ext (reesAlgebra.gradeZeroEquiv_apply (J K v))
  have hB : b = Proj.toSpecCoeff (R := Plane K) G := by
    change Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (reesAlgebra.gradeZeroEquiv (J K v)).toRingHom) =
      Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (algebraMap (Plane K) (G 0)))
    rw [h0]
  have hA : a ≫ b = Spec.map (CommRingCat.ofHom (β K v i c)) :=
    (congrArg (fun k => a ≫ k) hB).trans
      (Proj.awayι_toSpecCoeff G (hd K v i c) Nat.zero_lt_one)
  change (a ≫ j) ≫ π = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f => a ≫ f) (originalCobleDVRFirstLeft_cartesian K v).w.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ z) hA)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
