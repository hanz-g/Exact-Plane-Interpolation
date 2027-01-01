import EPISharedFormalCohomology
import EPISharedNativeOriginalSignedPlaneHigherZero
import EPIPaperICriticalOriginalProjectivePlaneProper

/-! Higher vanishing on the literal formal scalar base of the original
signed Fin3 plane. Apply the actual official flat base-change isomorphism
to the actual field cohomology vanishing, with actual quasi-coherence
from cofinal rank-one frames; no new field or chart model is selected. -/
namespace BiranII.NativeFormalPlaneSignedHigherZero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open EPIShared.NativeOriginalSignedPlaneHigherZero BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

variable (k : Type u) [Field k]
local notation "DVR" => (PowerSeries k)
local notation "PG" => (MvPolynomial.homogeneousSubmodule (Fin 3) k)
abbrev signedPlaneCoeff (K : Type u) [Field K] :
    Proj (MvPolynomial.homogeneousSubmodule (Fin 3) K) ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecCoeff (R := K) (MvPolynomial.homogeneousSubmodule (Fin 3) K)
local notation "πplane" => (signedPlaneCoeff k)
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k DVR)))

/-- The homogeneous coordinate opens provide frames in every signed degree. -/
theorem signedPlaneFrames (d : ℤ) : HasNativeCofinalFrames (Proj.twistingSheaf PG d) :=
  proj_hasNativeCofinalFrames (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)
    (fun i => MvPolynomial.X_mem_homogeneousSubmodule i)
    (Proj.iSup_basicOpen_eq_top PG MvPolynomial.X (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le) d

theorem actual_native_formal_plane_signed_higher_zero
    (d : ℤ) (hd : -2 ≤ d) (q : ℕ) :
    let DR := (Scheme.Modules.pullback (pullback.fst πplane gk)).obj
      (Proj.twistingSheaf PG d)
    Subsingleton (Cohomology DR (q+2)) := by
  intro DR
  let _ : IsProper πplane := original_projective_plane_to_coefficient_isProper k
  let M := Proj.twistingSheaf PG d
  let _ : Subsingleton (Cohomology M (q+2)) :=
    actual_original_signed_plane_higher_zero k d hd q
  exact (EPI.Shared.Formal.baseChange πplane M (signedPlaneFrames k d) (q+2)).toEquiv.subsingleton_congr.mp inferInstance
end
end BiranII.NativeFormalPlaneSignedHigherZero
