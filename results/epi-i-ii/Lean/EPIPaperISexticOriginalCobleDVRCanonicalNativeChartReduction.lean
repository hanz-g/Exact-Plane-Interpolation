import EPIPaperISexticOriginalCobleDVRSecondSelectedSections
import EPIPaperISexticOriginalCobleDVRReesAwayCoefficientCut

/-! The single true conductor chart is not an abstract affine ring:
here its old fibre is the actual old Rees chart, including its genuine
affine polynomial coefficient map. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIOneMarkedRees HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev G := reesAlgebra.grade (J K v)
private abbrev G₀ := reesAlgebra.grade (J₀ K)
private abbrev F := originalCobleDVRMarkedReesGradedCut K v
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev d (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedReesDenominator K v t (1 : Plane K)
private abbrev hd (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedReesDenominator_degree K v t (1 : Plane K)
private abbrev m (s : actualReesIndex (J₀ K)) := actualReesMonomial (J₀ K) s
private abbrev B (t : actualReesIndex (J K v)) := Away (G K v) (d K v t)

private def oldDvrAwayIndexTransport (a b : reesAlgebra (J₀ K)) (h : a=b) :
    Away (G₀ K) a ≃+* Away (G₀ K) b := by
  subst b
  exact RingEquiv.refl _

theorem originalCobleDVRCanonicalConductor_moving_index_cut
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v)) (ht : (ρ K) t.val = s.val) :
    F K v (d K v t) = m K s := by
  have h := originalCobleDVRSelectedReesDenominator_cut K v t 1 s 1 ht (map_one (ρ K))
  change F K v (d K v t) = algebraMap (Poly₂ K) (reesAlgebra (J₀ K)) 1 * m K s at h
  simpa only [map_one,one_mul] using h

def originalCobleDVRCanonicalNativeChartReduction
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v)) (ht : (ρ K) t.val = s.val) :
    B K v t →+* actualReesChart (J₀ K) s :=
  (oldDvrAwayIndexTransport K _ _
    (originalCobleDVRCanonicalConductor_moving_index_cut K v s t ht)).toRingHom.comp
      (Away.map (F K v) (d K v t))

private theorem oldDvrAwayIndexTransport_coeff (a b : reesAlgebra (J₀ K))
    (h : a=b) (p : Poly₂ K) :
    oldDvrAwayIndexTransport K a b h (originalCobleOldReesAwayCoeff K a p) =
      originalCobleOldReesAwayCoeff K b p := by
  subst b
  rfl

theorem originalCobleDVRCanonicalNativeChartReduction_coeff
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v)) (ht : (ρ K) t.val = s.val)
    (p : Plane K) :
    originalCobleDVRCanonicalNativeChartReduction K v s t ht
      (originalCobleDVRReesAwayCoeff K v (d K v t) p) =
      originalCobleOldReesAwayCoeff K (m K s) ((ρ K) p) := by
  let e := oldDvrAwayIndexTransport K (F K v (d K v t)) (m K s)
    (originalCobleDVRCanonicalConductor_moving_index_cut K v s t ht)
  change e (Away.map (F K v) (d K v t)
    (originalCobleDVRReesAwayCoeff K v (d K v t) p)) = _
  have hp := RingHom.congr_fun
    (originalCobleDVRReesAwayCoeff_actual_cut K v (d K v t) (hd K v t)) p
  exact (congrArg (fun x => e x) hp).trans
    (oldDvrAwayIndexTransport_coeff K _ _ _ ((ρ K) p))

private theorem oldDvrTransportedCut_cartesian
    (t : actualReesIndex (J K v))
    (b : reesAlgebra (J₀ K)) (hb : b ∈ G₀ K 1) (h : F K v (d K v t) = b) :
    IsPullback
      (Spec.map (CommRingCat.ofHom ((oldDvrAwayIndexTransport K (F K v (d K v t)) b h).toRingHom.comp
        (Away.map (F K v) (d K v t)))))
      (Proj.awayι (G₀ K) b hb Nat.zero_lt_one ≫ originalCobleOldLeftEmbedding K)
      (recoveredCobleDVRNativeSelectedChart K v (d K v t) (hd K v t))
      (originalCobleDVROldToFirst K v) := by
  subst b
  change IsPullback
    (Spec.map (CommRingCat.ofHom (Away.map (F K v) (d K v t))))
    (Proj.awayι (G₀ K) (F K v (d K v t)) ((F K v).map_mem (hd K v t)) Nat.zero_lt_one ≫
       originalCobleOldLeftEmbedding K)
    (recoveredCobleDVRNativeSelectedChart K v (d K v t) (hd K v t))
    (originalCobleDVROldToFirst K v)
  exact (originalCobleDVRMarkedProjCut_open_square K v (d K v t) (hd K v t)
    Nat.zero_lt_one).paste_vert (originalCobleDVROldToFirst_left_chart K v)

theorem originalCobleDVRCanonicalNativeChartReduction_cartesian
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v)) (ht : (ρ K) t.val = s.val) :
    IsPullback (Spec.map (CommRingCat.ofHom (originalCobleDVRCanonicalNativeChartReduction K v s t ht)))
      (originalCobleOldReesAffineToGlued K s)
      (recoveredCobleDVRNativeSelectedChart K v (d K v t) (hd K v t))
      (originalCobleDVROldToFirst K v) := by
  exact oldDvrTransportedCut_cartesian K v t (m K s)
    (reesAlgebra.monomialDegreeOne_mem_grade s.property.1)
    (originalCobleDVRCanonicalConductor_moving_index_cut K v s t ht)

end EPIPaperISexticProj.E0AlgebraicSpecialization
