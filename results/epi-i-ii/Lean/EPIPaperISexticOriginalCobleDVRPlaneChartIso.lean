import EPIPaperISexticOriginalCobleDVRProjectiveMarks
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! Identify the X₀ chart of the marked family using the given parametrization. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]
local notation "Dvr" => PowerSeries K
local notation "P" => MvPolynomial (Fin 3) Dvr
local notation "G" => originalCobleDVRPlaneGrading K
local notation "X₀" => originalCobleDVRPlane_X₀ K
local notation "B" => HomogeneousLocalization.Away G X₀

private def dvrRecoveredCoordinateEval : P →+* Plane K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.cases (1 : Plane K) (fun j : Fin 2 => MvPolynomial.X j))

private theorem dvrRecoveredCoordinateEval_X₀ : dvrRecoveredCoordinateEval K X₀ = 1 :=
  MvPolynomial.eval₂Hom_X' _ _ _

private def dvrRecoveredFullRatio (j : Fin 3) : B :=
  TauCeti.MvPolynomial.awayXRatio (R := Dvr) 0 j

/-- The variable of index j in the original affine plane is X_{j+1}/X₀. -/
def originalCobleDVRPlaneRatio (j : Fin 2) : B := dvrRecoveredFullRatio K j.succ

private def dvrRecoveredCoefficient : Dvr →+* B :=
  (fromZeroRingHom G (Submonoid.powers X₀)).comp (algebraMap Dvr (G 0))

/-- The inverse uses precisely the old coefficient arrow and normalized variables. -/
def originalCobleDVRPlaneToChart : Plane K →+* B :=
  MvPolynomial.eval₂Hom (dvrRecoveredCoefficient K) (originalCobleDVRPlaneRatio K)

private def dvrRecoveredFullRatioEval : P →+* B :=
  MvPolynomial.eval₂Hom (dvrRecoveredCoefficient K) (dvrRecoveredFullRatio K)

private theorem dvrRecoveredCoordinateEval_X_succ (i : Fin 2) :
    dvrRecoveredCoordinateEval K (MvPolynomial.X i.succ) = MvPolynomial.X i :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem dvrRecovered_eval_factor :
    (originalCobleDVRPlaneToChart K).comp (dvrRecoveredCoordinateEval K) =
      dvrRecoveredFullRatioEval K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have h₁ : dvrRecoveredCoordinateEval K (MvPolynomial.C a) = MvPolynomial.C a :=
      MvPolynomial.eval₂Hom_C _ _ _
    have h₂ : originalCobleDVRPlaneToChart K (MvPolynomial.C a) =
        dvrRecoveredCoefficient K a := MvPolynomial.eval₂Hom_C _ _ _
    have h₃ : dvrRecoveredFullRatioEval K (MvPolynomial.C a) =
        dvrRecoveredCoefficient K a := MvPolynomial.eval₂Hom_C _ _ _
    change originalCobleDVRPlaneToChart K (dvrRecoveredCoordinateEval K (MvPolynomial.C a)) =
      dvrRecoveredFullRatioEval K (MvPolynomial.C a)
    exact (congrArg (originalCobleDVRPlaneToChart K) h₁).trans (h₂.trans h₃.symm)
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · have h₁ : originalCobleDVRPlaneToChart K (1 : Plane K) = (1 : B) :=
        map_one (originalCobleDVRPlaneToChart K)
      have h₂ : dvrRecoveredFullRatioEval K (MvPolynomial.X (0 : Fin 3)) =
          dvrRecoveredFullRatio K 0 := MvPolynomial.eval₂Hom_X' _ _ _
      have h₃ : dvrRecoveredFullRatio K 0 = (1 : B) :=
        TauCeti.MvPolynomial.awayXRatio_self (R := Dvr) (0 : Fin 3)
      change originalCobleDVRPlaneToChart K (dvrRecoveredCoordinateEval K X₀) =
        dvrRecoveredFullRatioEval K X₀
      exact (congrArg (originalCobleDVRPlaneToChart K) (dvrRecoveredCoordinateEval_X₀ K)).trans
        (h₁.trans ((h₂.trans h₃).symm))
    · have h₁ : originalCobleDVRPlaneToChart K (MvPolynomial.X i) =
          dvrRecoveredFullRatio K i.succ := MvPolynomial.eval₂Hom_X' _ _ _
      have h₂ : dvrRecoveredFullRatioEval K (MvPolynomial.X i.succ) =
          dvrRecoveredFullRatio K i.succ := MvPolynomial.eval₂Hom_X' _ _ _
      change originalCobleDVRPlaneToChart K
        (dvrRecoveredCoordinateEval K (MvPolynomial.X i.succ)) =
        dvrRecoveredFullRatioEval K (MvPolynomial.X i.succ)
      exact (congrArg (originalCobleDVRPlaneToChart K)
        (dvrRecoveredCoordinateEval_X_succ K i)).trans (h₁.trans h₂.symm)

private theorem dvrRecovered_X₀_unit :
    IsUnit (dvrRecoveredCoordinateEval K X₀) :=
  (dvrRecoveredCoordinateEval_X₀ K).symm ▸ isUnit_one

/-- The old named dehomogenization evaluated on an actual homogeneous
fraction, whose denominator maps to one. -/
private theorem dvrRecovered_dehom_mk (n : ℕ) (p : P) (hp : p ∈ G (n • (1 : ℕ))) :
    originalCobleDVRPlaneDehom K
      (Away.mk G (originalCobleDVRPlane_X₀_degree K) n p hp) =
      dvrRecoveredCoordinateEval K p := by
  have hu : (dvrRecovered_X₀_unit K).unit = (1 : (Plane K)ˣ) :=
    Units.ext ((dvrRecovered_X₀_unit K).unit_spec.trans (dvrRecoveredCoordinateEval_X₀ K))
  change Away.lift G (dvrRecoveredCoordinateEval K) (dvrRecovered_X₀_unit K)
    (Away.mk G (originalCobleDVRPlane_X₀_degree K) n p hp) = _
  rw [Away.lift_mk, hu, one_pow, inv_one, Units.val_one, mul_one]

private theorem dvrRecovered_dehom_coeff (a : Dvr) :
    originalCobleDVRPlaneDehom K (dvrRecoveredCoefficient K a) = MvPolynomial.C a := by
  let z : G 0 := algebraMap Dvr (G 0) a
  have hl : originalCobleDVRPlaneDehom K (dvrRecoveredCoefficient K a) =
      dvrRecoveredCoordinateEval K (z : P) := by
    change Away.lift G (dvrRecoveredCoordinateEval K) (dvrRecovered_X₀_unit K)
      (fromZeroRingHom G (Submonoid.powers X₀) z) = dvrRecoveredCoordinateEval K (z : P)
    simpa only [HomogeneousLocalization.algebraMap_eq] using
      (Away.lift_algebraMap (𝒜 := G) (dvrRecoveredCoordinateEval K)
        (dvrRecovered_X₀_unit K) z)
  have hz : (z : P) = MvPolynomial.C a := SetLike.GradeZero.coe_algebraMap G a
  exact hl.trans ((congrArg (dvrRecoveredCoordinateEval K) hz).trans
    (MvPolynomial.eval₂Hom_C _ _ a))

private theorem dvrRecovered_dehom_ratio (i : Fin 2) :
    originalCobleDVRPlaneDehom K (originalCobleDVRPlaneRatio K i) = MvPolynomial.X i := by
  have hp : (MvPolynomial.X i.succ : P) ∈ G (1 • (1 : ℕ)) :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (by simpa using MvPolynomial.isHomogeneous_X Dvr i.succ)
  have hr : originalCobleDVRPlaneRatio K i =
      Away.mk G (originalCobleDVRPlane_X₀_degree K) 1 (MvPolynomial.X i.succ) hp := rfl
  exact (congrArg (originalCobleDVRPlaneDehom K) hr).trans
    ((dvrRecovered_dehom_mk K 1 (MvPolynomial.X i.succ) hp).trans
      (dvrRecoveredCoordinateEval_X_succ K i))

theorem originalCobleDVRPlaneDehom_comp_toChart :
    (originalCobleDVRPlaneDehom K).comp (originalCobleDVRPlaneToChart K) =
      RingHom.id (Plane K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalCobleDVRPlaneDehom K (originalCobleDVRPlaneToChart K (MvPolynomial.C a)) =
      MvPolynomial.C a
    have ha : originalCobleDVRPlaneToChart K (MvPolynomial.C a) =
        dvrRecoveredCoefficient K a := MvPolynomial.eval₂Hom_C _ _ _
    exact (congrArg (originalCobleDVRPlaneDehom K) ha).trans (dvrRecovered_dehom_coeff K a)
  · intro i
    change originalCobleDVRPlaneDehom K (originalCobleDVRPlaneToChart K (MvPolynomial.X i)) =
      MvPolynomial.X i
    have hi : originalCobleDVRPlaneToChart K (MvPolynomial.X i) =
        originalCobleDVRPlaneRatio K i := MvPolynomial.eval₂Hom_X' _ _ _
    exact (congrArg (originalCobleDVRPlaneDehom K) hi).trans (dvrRecovered_dehom_ratio K i)

private theorem dvrRecovered_full_eval_mk (n : ℕ) (p : P) (hp : p ∈ G (n • (1 : ℕ))) :
    dvrRecoveredFullRatioEval K p =
      Away.mk G (originalCobleDVRPlane_X₀_degree K) n p hp := by
  have hh : p.IsHomogeneous n :=
    (MvPolynomial.mem_homogeneousSubmodule n p).mp (by simpa only [Nat.nsmul_eq_mul, mul_one] using hp)
  have h := @MvPolynomial.IsHomogeneous.aeval_awayXRatio Dvr (Fin 3) _ n p hh (0 : Fin 3)
  change dvrRecoveredFullRatioEval K p =
    Away.mk G (originalCobleDVRPlane_X₀_degree K) n p hp at h
  exact h

theorem originalCobleDVRPlaneToChart_comp_dehom :
    (originalCobleDVRPlaneToChart K).comp (originalCobleDVRPlaneDehom K) = RingHom.id B := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective G (originalCobleDVRPlane_X₀_degree K) z
  change originalCobleDVRPlaneToChart K (originalCobleDVRPlaneDehom K
      (Away.mk G (originalCobleDVRPlane_X₀_degree K) n p hp)) =
    Away.mk G (originalCobleDVRPlane_X₀_degree K) n p hp
  exact (congrArg (originalCobleDVRPlaneToChart K) (dvrRecovered_dehom_mk K n p hp)).trans
    ((RingHom.congr_fun (dvrRecovered_eval_factor K) p).trans (dvrRecovered_full_eval_mk K n p hp))

def originalCobleDVRPlaneChartRingEquiv : B ≃+* Plane K :=
  RingEquiv.ofRingHom (originalCobleDVRPlaneDehom K) (originalCobleDVRPlaneToChart K)
    (originalCobleDVRPlaneDehom_comp_toChart K) (originalCobleDVRPlaneToChart_comp_dehom K)

def originalCobleDVRPlaneChartIso :
    Spec (CommRingCat.of (Plane K)) ≅ (originalCobleDVRPlane_X₀Open K).toScheme :=
  Scheme.Spec.mapIso (originalCobleDVRPlaneChartRingEquiv K).toCommRingCatIso.op ≪≫
    (Proj.basicOpenIsoSpec G X₀ (originalCobleDVRPlane_X₀_degree K) Nat.zero_lt_one).symm

theorem originalCobleDVRPlaneChartIso_hom_ι :
    (originalCobleDVRPlaneChartIso K).hom ≫ (originalCobleDVRPlane_X₀Open K).ι =
      originalCobleDVRPlaneParameterization K := by
  change (Spec.map (CommRingCat.ofHom (originalCobleDVRPlaneDehom K)) ≫
      (Proj.basicOpenIsoSpec G X₀ (originalCobleDVRPlane_X₀_degree K) Nat.zero_lt_one).inv) ≫
      (originalCobleDVRPlane_X₀Open K).ι = _
  rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι]

theorem originalCobleDVRPlaneParameterization_isOpenImmersion :
    IsOpenImmersion (originalCobleDVRPlaneParameterization K) := by
  let e := originalCobleDVRPlaneChartIso K
  let _ : IsIso e.hom := e.isIso_hom
  have h := IsOpenImmersion.comp e.hom (originalCobleDVRPlane_X₀Open K).ι
  exact Eq.mp (congrArg (fun f : Spec (CommRingCat.of (Plane K)) ⟶ originalCobleDVRPlane K =>
    IsOpenImmersion f) (originalCobleDVRPlaneChartIso_hom_ι K)) h

theorem originalCobleDVRPlaneParameterization_range :
    Set.range (originalCobleDVRPlaneParameterization K) =
      (originalCobleDVRPlane_X₀Open K : Set (originalCobleDVRPlane K)) := by
  let e := originalCobleDVRPlaneChartIso K
  let _ : IsIso e.hom := e.isIso_hom
  have h := Scheme.Hom.opensRange_comp_of_isIso e.hom (originalCobleDVRPlane_X₀Open K).ι
  have hh := congrArg (fun W : (originalCobleDVRPlane K).Opens =>
    (W : Set (originalCobleDVRPlane K))) (h.trans (originalCobleDVRPlane_X₀Open K).opensRange_ι)
  change Set.range (e.hom ≫ (originalCobleDVRPlane_X₀Open K).ι) =
    (originalCobleDVRPlane_X₀Open K : Set (originalCobleDVRPlane K)) at hh
  exact (congrArg (fun f : Spec (CommRingCat.of (Plane K)) ⟶ originalCobleDVRPlane K =>
    Set.range f) (originalCobleDVRPlaneChartIso_hom_ι K)).symm.trans hh

end EPIPaperISexticProj.E0AlgebraicSpecialization
