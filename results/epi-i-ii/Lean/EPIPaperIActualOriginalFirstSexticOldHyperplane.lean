import EPIPaperIActualOriginalMarkedSexticTwistGlobalIso
import EPIPaperIActualOriginalFirstSexticNormalizedPlaneMap
import EPIPaperIActualOriginalFirstStrictSexticWeightedTensorInverse

/-! The original marked strict sextic normalization in the very same
old surface pulls back the old labelled positive hyperplane twists to
O(6d), using its actual plane arrow and the verified tau label rename.
This is the hyperplane factor of O(36-40) in Lemma 2.4. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.BlowBase
open BiranII.OriginalTauFirstPlaneLabels BiranII.OriginalTauFirstPositiveTwisting
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]
private abbrev labelledTwist (d : ℕ) := Proj.twistingSheaf
  (homogeneousSubmodule (Option (Fin 2)) K) (d : ℤ)

variable [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {W : Ten → Fin 2 → PowerSeries K}

abbrev markedOldHyperplaneOnX (d : ℕ) :=
  (Scheme.Modules.pullback (BlowCenter.down (specialList e))).obj
    ((Scheme.Modules.pullback (tauFirstPlaneIso K).inv).obj (labelledTwist K d))

/-- For the SAME supplied original normalization E and its actual
plane-map equality, the literal old hyperplane factor restricts
to O(6d). In particular d=6 gives the required O(36). -/
def actualOriginalFirstSexticOldHyperplaneIso
    (V : LocalDisk.Cover Y s)
    (E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hMap : (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
      actualOriginalMarkedSexticToPlane K e) (d : ℕ) :
    (Scheme.Modules.pullback (E.inv ≫ (FiberEquation.center V).subschemeι)).obj
      (markedOldHyperplaneOnX K (e := e) d) ≅
      Proj.twistingSheaf (homogeneousSubmodule (Fin 2) K) ((6*d : ℕ) : ℤ) :=
  let j := E.inv ≫ (FiberEquation.center V).subschemeι
  let p := BlowCenter.down (specialList e)
  let L := markedTargetTwist K d
  let eLabel := Classical.choice (actual_original_tau_first_inverse_positive_twisting K d)
  ((Scheme.Modules.pullback p ⋙ Scheme.Modules.pullback j).mapIso eLabel) ≪≫
    (pullbackComp j p).app L ≪≫
    (pullbackCongr hMap).app L ≪≫ markedSexticNativeTwistIso K e d

/-- A single actual original normalization works for the ground map,
the plane map, and every positive hyperplane twist. Both geometric
Complete data are the existing original inputs, with no extra
degree or pullback hypothesis. -/
theorem actual_original_first_sextic_normalized_old_hyperplane
    (V : LocalDisk.Cover Y s) (a : FiberEquation.Complete V W)
    (b : ProperBridge.Complete V) :
    ∃ E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1,
      E.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V ∧
      (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
        actualOriginalMarkedSexticToPlane K e ∧
      ∀ d : ℕ, Nonempty ((Scheme.Modules.pullback (E.inv ≫ (FiberEquation.center V).subschemeι)).obj
        (markedOldHyperplaneOnX K (e := e) d) ≅
        Proj.twistingSheaf (homogeneousSubmodule (Fin 2) K) ((6*d : ℕ) : ℤ)) := by
  obtain ⟨E,hGround,hMap⟩ := actual_original_first_sextic_normalized_plane_map K a b
  exact ⟨E,hGround,hMap,fun d => ⟨actualOriginalFirstSexticOldHyperplaneIso K V E hMap d⟩⟩

end
end EPI.Incidence.Coble.FirstNormalNativeLine
