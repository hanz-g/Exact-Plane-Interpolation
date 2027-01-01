import EPIPaperISexticOriginalCobleDVRMarkedReesCut
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The genuine original marked Proj cut, as an arrow from the existing old left Rees arm to the
relative Rees Proj. It lies over coefficient reduction and restricts to the actual standard open
square. This is not the Cartesian base change to the central plane. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIOneMarkedRees BiranII AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HomogeneousLocalization
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
local notation "J" => fun v : Fin 10 → K × K => center (originalCobleDVRMarkedArc K v)
local notation "J₀" => OriginalCobleOldCoordinateCenter K
local notation "G" => fun v : Fin 10 → K × K => reesAlgebra.grade (J v)
local notation "G₀" => reesAlgebra.grade J₀
local notation "φ" => originalCobleDVRMarkedReesGradedCut K
local notation "ρ" => MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))

private theorem originalCobleDVRReesCut_irrelevant (v : Fin 10 → K × K) :
    HomogeneousIdeal.irrelevant G₀ ≤ (HomogeneousIdeal.irrelevant (G v)).map (φ v) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective (φ v)
    (originalCobleDVRMarkedReesCut_surjective K v)

def originalCobleDVRMarkedProjCut (v : Fin 10 → K × K) :
    OriginalCobleOldLeftReesArm K ⟶ Proj (G v) :=
  Proj.map (φ v) (originalCobleDVRReesCut_irrelevant K v)

private theorem originalCobleDVRReesCut_zero_coeff (v : Fin 10 → K × K) :
    ((φ v).gradedZeroRingHom).comp (algebraMap (Plane K) ((G v) 0)) =
      (algebraMap (Poly₂ K) (G₀ 0)).comp ρ := by
  apply RingHom.ext
  intro a
  apply Subtype.ext
  change φ v (↑(algebraMap (Plane K) ((G v) 0) a) : reesAlgebra (J v)) =
    (↑(algebraMap (Poly₂ K) (G₀ 0) (ρ a)) : reesAlgebra J₀)
  rw [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap]
  exact originalCobleDVRMarkedReesGradedCut_scalar K v a

theorem reesProjToCoeff {A : Type u} [CommRing A] (I : Ideal A) :
    BiranII.reesProjToBaseSpec I = Proj.toSpecCoeff (R := A) (reesAlgebra.grade I) := by
  have hr : (reesAlgebra.gradeZeroEquiv I).toRingHom =
      algebraMap A (reesAlgebra.grade I 0) := RingHom.ext (reesAlgebra.gradeZeroEquiv_apply I)
  change Proj.toSpecZero (reesAlgebra.grade I) ≫
      Spec.map (CommRingCat.ofHom (reesAlgebra.gradeZeroEquiv I).toRingHom) =
    Proj.toSpecZero (reesAlgebra.grade I) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (reesAlgebra.grade I 0)))
  rw [hr]

theorem originalCobleDVRMarkedProjCut_over_base (v : Fin 10 → K × K) :
    originalCobleDVRMarkedProjCut K v ≫ BiranII.reesProjToBaseSpec (J v) =
      BiranII.reesProjToBaseSpec J₀ ≫ Spec.map (CommRingCat.ofHom ρ) := by
  rw [reesProjToCoeff (J v), reesProjToCoeff J₀]
  simp only [originalCobleDVRMarkedProjCut, Proj.toSpecCoeff_def, Category.assoc,
    Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    originalCobleDVRReesCut_zero_coeff K v]

theorem originalCobleDVRMarkedProjCut_open_square
    (v : Fin 10 → K × K) (s : reesAlgebra (J v)) {d : ℕ}
    (hs : s ∈ (G v) d) (hd : 0 < d) :
    IsPullback (Spec.map (CommRingCat.ofHom (Away.map (φ v) s)))
      (Proj.awayι G₀ (φ v s) ((φ v).map_mem hs) hd)
      (Proj.awayι (G v) s hs hd) (originalCobleDVRMarkedProjCut K v) := by
  let hI := originalCobleDVRReesCut_irrelevant K v
  have hcomp :
      Proj.awayι G₀ (φ v s) ((φ v).map_mem hs) hd ≫ originalCobleDVRMarkedProjCut K v =
        Spec.map (CommRingCat.ofHom (Away.map (φ v) s)) ≫ Proj.awayι (G v) s hs hd :=
    Proj.awayι_comp_map (φ v) hI hd s hs
  apply IsOpenImmersion.isPullback _ _ _ _ hcomp
  rw [Proj.opensRange_awayι, Proj.opensRange_awayι]
  exact Proj.map_preimage_basicOpen (φ v) hI s

end EPIPaperISexticProj.E0AlgebraicSpecialization
