import EPIPaperISexticOriginalCobleDVRMarkGraphs
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The original marked DVR graphs on the actual relative projective
plane, through the original X₀ standard open. The structural coefficient
projection and the factorization use exactly the verified affine graphs. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
local notation "Dvr" => PowerSeries K
local notation "S" => MvPolynomial (Fin 3) Dvr
abbrev originalCobleDVRPlaneGrading := MvPolynomial.homogeneousSubmodule (Fin 3) Dvr
local notation "G" => originalCobleDVRPlaneGrading K

abbrev originalCobleDVRPlane := Proj G
abbrev originalCobleDVRPlane_X₀ : S := MvPolynomial.X (0 : Fin 3)

theorem originalCobleDVRPlane_X₀_degree : originalCobleDVRPlane_X₀ K ∈ G 1 :=
  (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X Dvr 0)

abbrev originalCobleDVRPlane_X₀Open : (originalCobleDVRPlane K).Opens :=
  Proj.basicOpen G (originalCobleDVRPlane_X₀ K)

private def relativeCoordinateEvaluation : S →+* Plane K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.cases (1 : Plane K) (fun j : Fin 2 => MvPolynomial.X j))

private theorem relativeCoordinate_X₀unit :
    IsUnit (relativeCoordinateEvaluation K (originalCobleDVRPlane_X₀ K)) := by
  have h : relativeCoordinateEvaluation K (originalCobleDVRPlane_X₀ K) = 1 :=
    MvPolynomial.eval₂Hom_X' _ _ _
  exact h.symm ▸ isUnit_one

def originalCobleDVRPlaneDehom :
    Away G (originalCobleDVRPlane_X₀ K) →+* Plane K :=
  Away.lift G (relativeCoordinateEvaluation K) (relativeCoordinate_X₀unit K)

private def relativeX₀Coeff : Dvr →+* Away G (originalCobleDVRPlane_X₀ K) :=
  (fromZeroRingHom G (Submonoid.powers (originalCobleDVRPlane_X₀ K))).comp (algebraMap Dvr (G 0))

private theorem originalCobleDVRPlaneDehom_coeff (x : Dvr) :
    originalCobleDVRPlaneDehom K (relativeX₀Coeff K x) =
      MvPolynomial.C x := by
  let z : G 0 := algebraMap Dvr (G 0) x
  have hc : relativeX₀Coeff K x =
      fromZeroRingHom G (Submonoid.powers (originalCobleDVRPlane_X₀ K)) z := rfl
  have hLift : originalCobleDVRPlaneDehom K
      (fromZeroRingHom G (Submonoid.powers (originalCobleDVRPlane_X₀ K)) z) =
        relativeCoordinateEvaluation K (z : S) := by
    simpa only [originalCobleDVRPlaneDehom, HomogeneousLocalization.algebraMap_eq] using
      (Away.lift_algebraMap (𝒜 := G) (relativeCoordinateEvaluation K) (relativeCoordinate_X₀unit K) z)
  have hz : (z : S) = MvPolynomial.C x := SetLike.GradeZero.coe_algebraMap G x
  exact (congrArg (originalCobleDVRPlaneDehom K) hc).trans
    (hLift.trans ((congrArg (relativeCoordinateEvaluation K) hz).trans
      (MvPolynomial.eval₂Hom_C _ _ x)))

abbrev originalCobleDVRPlaneParameterization :
    Spec (CommRingCat.of (Plane K)) ⟶ originalCobleDVRPlane K :=
  Spec.map (CommRingCat.ofHom (originalCobleDVRPlaneDehom K)) ≫
    Proj.awayι G (originalCobleDVRPlane_X₀ K) (originalCobleDVRPlane_X₀_degree K) Nat.zero_lt_one

theorem originalCobleDVRPlaneParameterization_over_base :
    originalCobleDVRPlaneParameterization K ≫ Proj.toSpecCoeff (R := Dvr) G =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : Dvr →+* Plane K)) := by
  let C : Dvr →+* Plane K := MvPolynomial.C
  let a := Spec.map (CommRingCat.ofHom (originalCobleDVRPlaneDehom K))
  let b := Proj.awayι G (originalCobleDVRPlane_X₀ K) (originalCobleDVRPlane_X₀_degree K) Nat.zero_lt_one
  have h : b ≫ Proj.toSpecCoeff (R := Dvr) G = Spec.map
      (CommRingCat.ofHom (relativeX₀Coeff K)) :=
    Proj.awayι_toSpecCoeff G (originalCobleDVRPlane_X₀_degree K) Nat.zero_lt_one
  have hr : (originalCobleDVRPlaneDehom K).comp
      (relativeX₀Coeff K) = C :=
    RingHom.ext (originalCobleDVRPlaneDehom_coeff K)
  change (a ≫ b) ≫ Proj.toSpecCoeff (R := Dvr) G = Spec.map (CommRingCat.ofHom C)
  rw [Category.assoc, h]
  change Spec.map (CommRingCat.ofHom (originalCobleDVRPlaneDehom K)) ≫ _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hr]

private theorem originalCobleDVRPlaneParameterization_preimage :
    (originalCobleDVRPlaneParameterization K) ⁻¹ᵁ originalCobleDVRPlane_X₀Open K = ⊤ := by
  let a := Spec.map (CommRingCat.ofHom (originalCobleDVRPlaneDehom K))
  let b := Proj.awayι G (originalCobleDVRPlane_X₀ K) (originalCobleDVRPlane_X₀_degree K) Nat.zero_lt_one
  have hb : b ⁻¹ᵁ originalCobleDVRPlane_X₀Open K = ⊤ :=
    top_unique (Proj.top_le_awayι_preimage_basicOpen (𝒜 := G)
      (originalCobleDVRPlane_X₀_degree K) Nat.zero_lt_one)
  change a ⁻¹ᵁ (b ⁻¹ᵁ originalCobleDVRPlane_X₀Open K) = ⊤
  exact (congrArg (fun U : (Spec (CommRingCat.of (Away G (originalCobleDVRPlane_X₀ K)))).Opens =>
    a ⁻¹ᵁ U) hb).trans (Scheme.Hom.preimage_top a)

variable [CharZero K] [IsAlgClosed K]

def originalCobleDVRProjectiveMark (v : Fin 10 → K × K) (i : Fin 10) :
    Spec (CommRingCat.of Dvr) ⟶ originalCobleDVRPlane K :=
  originalCobleDVRMarkGraph K v i ≫ originalCobleDVRPlaneParameterization K

theorem originalCobleDVRProjectiveMark_is_section (v : Fin 10 → K × K) (i : Fin 10) :
    originalCobleDVRProjectiveMark K v i ≫ Proj.toSpecCoeff (R := Dvr) G = 𝟙 _ := by
  rw [originalCobleDVRProjectiveMark, Category.assoc, originalCobleDVRPlaneParameterization_over_base]
  exact originalCobleDVRMarkGraph_is_section K v i

theorem originalCobleDVRProjectiveMark_preimage_X₀ (v : Fin 10 → K × K) (i : Fin 10) :
    (originalCobleDVRProjectiveMark K v i) ⁻¹ᵁ originalCobleDVRPlane_X₀Open K = ⊤ := by
  let m := originalCobleDVRMarkGraph K v i
  let a := originalCobleDVRPlaneParameterization K
  change m ⁻¹ᵁ (a ⁻¹ᵁ originalCobleDVRPlane_X₀Open K) = ⊤
  exact (congrArg (fun U : (Spec (CommRingCat.of (Plane K))).Opens => m ⁻¹ᵁ U)
    (originalCobleDVRPlaneParameterization_preimage K)).trans (Scheme.Hom.preimage_top m)

end EPIPaperISexticProj.E0AlgebraicSpecialization
