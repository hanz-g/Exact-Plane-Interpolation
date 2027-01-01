import EPIPaperIActualOriginalMarkedFrontProjectiveArrow
import EPIPaperIActualOriginalMarkedSexticToPlane

/-! Same original front parameter piece: the actual normalization
chart to the binary Proj followed by the newly glued native sextic
map is exactly its original old plane chart. Use the literal binary
coordinates and the genuine homogeneous fraction change of pivot.
The already verified front arrow is consumed, not reconstructed. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble
open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.ParameterOpen
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.ProjCoordinates
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {e : FieldOfDefinition →+* K} {F : MvPolynomial (Fin 3) K}

omit [CharZero K] in
private theorem liftCongr {S : Type u} [CommRing S]
    {f g : MvPolynomial (Fin 2) K →+* S} (h : f = g)
    (i : Fin 2) (hf : IsUnit (f (X i))) (hg : IsUnit (g (X i))) :
    Away.lift (markedBinaryGrade K) f hf = Away.lift (markedBinaryGrade K) g hg := by
  subst g
  rfl

theorem actual_original_marked_front_parameter_composite
    (U : ParameterOpen.Window e F) (Q : NormalBase.Quartics (point e)) (i : Fin 2)
    (hFront : U.index = .plain .front) :
    LineScheme.pull (LineScheme.invCoord U Q i) ≫ ProjCoordinates.standard K i ≫
      actualOriginalMarkedSexticToPlane K e =
    LineScheme.pull (ParameterOpen.project (U.piece Q i)) ≫ ProjectiveMarks.front K := by
  let G := U.piece Q i
  let S := ParameterOpen.Surface G
  let a := LineScheme.invCoord U Q i
  let P := ParameterOpen.project G
  let φ := a.comp (ProjCoordinates.single K).toAlgHom
  let ψAlg := a.comp (ParameterOpen.slope K i)
  let ψ := ψAlg.toRingHom
  let g := ProjCoordinates.homogeneousMap i φ
  have hMap : g = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact ((φ.comp (ProjCoordinates.dehom K i)).commutes r).trans
        (ψAlg.commutes r).symm
    · intro k
      change ProjCoordinates.homogeneousMap i φ (X k) = ψ (X k)
      rw [ProjCoordinates.normalized_entry]
      change a (ProjCoordinates.single K (ProjCoordinates.coords K i k)) =
        a (ParameterOpen.slope K i (X k))
      induction k using Fin.succAboveCases i with
      | x => rw [ProjCoordinates.pivot, map_one, ParameterOpen.slope, aeval_X, PlaneBlowup.ray_eq]
      | p k =>
        rw [ProjCoordinates.free, ProjCoordinates.single_X, ParameterOpen.slope, aeval_X]
        simp only [PlaneBlowup.ray, Fin.succAbove_ne, ite_false]
  obtain ⟨hu0,hNative⟩ := actual_original_marked_front_native_projective_arrow K U Q i hFront
  let f0 := actualOriginalMarkedFrontHomogeneousMap K U Q i
  have hF (k : Fin 3) : f0 (X k) = ψ (markedSexticForm K e k) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hV0 : IsUnit (ψ (markedSexticForm K e 0)) := hF 0 ▸ hu0
  let q := Away.lift (markedBinaryGrade K) ψ hV0
  have hXi : IsUnit (ψ (X i)) := by
    rw [← hMap, show g (X i) = 1 from ProjCoordinates.fixed i φ]
    exact isUnit_one
  have hgi : IsUnit (g (X i)) := by
    rw [show g (X i) = 1 from ProjCoordinates.fixed i φ]
    exact isUnit_one
  have hStd : LineScheme.pull a ≫ ProjCoordinates.standard K i = ProjCoordinates.projective i φ := by
    change LineScheme.pull a ≫
      (LineScheme.pull (ProjCoordinates.single K).toAlgHom ≫ inclusion K i) =
      LineScheme.pull φ ≫ inclusion K i
    rw [← Category.assoc,← LineScheme.pull_comp]
  have hFactor : LineScheme.pull a ≫ ProjCoordinates.standard K i =
      Spec.map (CommRingCat.ofHom q) ≫ markedSexticSourceChart K e 0 := by
    calc
      _ = ProjCoordinates.projective i φ := hStd
      _ = Spec.map (CommRingCat.ofHom (Away.lift (markedBinaryGrade K) g hgi)) ≫
          Proj.awayι (markedBinaryGrade K) (X i) (ProjCoordinates.lin K i) Nat.zero_lt_one :=
        ProjCoordinates.mk_projective i φ hgi
      _ = Spec.map (CommRingCat.ofHom (Away.lift (markedBinaryGrade K) ψ hXi)) ≫
          Proj.awayι (markedBinaryGrade K) (X i) (ProjCoordinates.lin K i) Nat.zero_lt_one :=
        congrArg (fun f => Spec.map (CommRingCat.ofHom f) ≫
          Proj.awayι (markedBinaryGrade K) (X i) (ProjCoordinates.lin K i) Nat.zero_lt_one)
          (liftCongr K hMap i hgi hXi)
      _ = _ := Proj.SpecMap_awayLift_awayι_eq ψ (ProjCoordinates.lin K i) Nat.zero_lt_one
        (markedSexticForm_grade K e 0) (by decide : 0 < 6) hXi hV0
  let g0 := ProjCoordinates.homogeneousMap (0 : Fin 3) P
  have hg0 : IsUnit (g0 (X 0)) := by
    rw [show g0 (X 0) = 1 from ProjCoordinates.fixed (0 : Fin 3) P]
    exact isUnit_one
  have hLiftEq : Away.lift (homogeneousSubmodule (Fin 3) K) f0 hu0 =
      Away.lift (homogeneousSubmodule (Fin 3) K) g0 hg0 := by
    have hComp :
        Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule (Fin 3) K) f0 hu0)) ≫
          Proj.awayι (homogeneousSubmodule (Fin 3) K) (X 0)
            (ProjCoordinates.lin K (0 : Fin 3)) Nat.zero_lt_one =
        Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule (Fin 3) K) g0 hg0)) ≫
          Proj.awayι (homogeneousSubmodule (Fin 3) K) (X 0)
            (ProjCoordinates.lin K (0 : Fin 3)) Nat.zero_lt_one :=
      hNative.trans (ProjCoordinates.mk_projective (0 : Fin 3) P hg0)
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective
      ((cancel_mono (Proj.awayι (homogeneousSubmodule (Fin 3) K) (X 0)
        (ProjCoordinates.lin K (0 : Fin 3)) Nat.zero_lt_one)).mp hComp))
  let θ := markedSexticAffineCoordinates K e 0
  have hCoef (r : K) : q (algebraMap K (MarkedSexticFormChart K e 0) r) = algebraMap K S r := by
    change Away.lift (markedBinaryGrade K) ψ hV0
      (algebraMap K (MarkedSexticFormChart K e 0) r) = _
    rw [← Away.mk_zero_eq_algebraMap (𝒜 := markedBinaryGrade K) (markedSexticForm_grade K e 0) r,
      Away.lift_mk]
    simp [ψ,ψAlg,S,G]
  have hRing : q.comp θ.toRingHom = P.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact ((congrArg q (θ.commutes r)).trans (hCoef r)).trans (P.commutes r).symm
    · intro k
      let j := (0 : Fin 3).succAbove k
      change q (θ (X k)) = P (X k)
      have hEntry : θ (X k) = markedSexticFormRatio K e 0 j := aeval_X _ _
      rw [hEntry]
      have hqMul : q (markedSexticFormRatio K e 0 j) * ψ (markedSexticForm K e 0) =
          ψ (markedSexticForm K e j) := by
        change Away.lift (markedBinaryGrade K) ψ hV0 (markedSexticFormRatio K e 0 j) *
          ψ (markedSexticForm K e 0) = _
        rw [markedSexticFormRatio,Away.lift_mk,pow_one,mul_assoc,hV0.val_inv_mul,mul_one]
      let z := Away.mk (homogeneousSubmodule (Fin 3) K)
        (ProjCoordinates.lin K (0 : Fin 3)) 1 (X j)
        (by simpa only [one_smul] using ProjCoordinates.lin K j)
      have hFMul : Away.lift (homogeneousSubmodule (Fin 3) K) f0 hu0 z * f0 (X 0) = f0 (X j) := by
        dsimp only [z]
        rw [Away.lift_mk,pow_one,mul_assoc,hu0.val_inv_mul,mul_one]
      have hGMul : Away.lift (homogeneousSubmodule (Fin 3) K) g0 hg0 z * g0 (X 0) = g0 (X j) := by
        dsimp only [z]
        rw [Away.lift_mk,pow_one,mul_assoc,hg0.val_inv_mul,mul_one]
      have hGEntry : g0 (X j) = P (X k) :=
        (ProjCoordinates.normalized_entry (0 : Fin 3) P j).trans
          (congrArg P (ProjCoordinates.free K (0 : Fin 3) k))
      have hGValue : Away.lift (homogeneousSubmodule (Fin 3) K) g0 hg0 z = P (X k) := by
        rw [show g0 (X 0) = 1 from ProjCoordinates.fixed (0 : Fin 3) P,mul_one,hGEntry] at hGMul
        exact hGMul
      apply hV0.mul_right_cancel
      calc
        _ = ψ (markedSexticForm K e j) := hqMul
        _ = f0 (X j) := (hF j).symm
        _ = Away.lift (homogeneousSubmodule (Fin 3) K) f0 hu0 z * f0 (X 0) := hFMul.symm
        _ = P (X k) * ψ (markedSexticForm K e 0) :=
          congrArg₂ (· * ·) ((RingHom.congr_fun hLiftEq z).trans hGValue) (hF 0)
  calc
    _ = (Spec.map (CommRingCat.ofHom q) ≫ markedSexticSourceChart K e 0) ≫
        actualOriginalMarkedSexticToPlane K e :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun f => f ≫ actualOriginalMarkedSexticToPlane K e) hFactor)
    _ = Spec.map (CommRingCat.ofHom q) ≫
        (markedSexticSourceChart K e 0 ≫ actualOriginalMarkedSexticToPlane K e) := Category.assoc _ _ _
    _ = Spec.map (CommRingCat.ofHom q) ≫ markedSexticPlaneChart K e 0 :=
      congrArg (Spec.map (CommRingCat.ofHom q) ≫ ·)
        (actual_original_marked_sextic_to_plane_chart K e 0)
    _ = _ := by
      change Spec.map (CommRingCat.ofHom q) ≫
        (Spec.map (CommRingCat.ofHom θ.toRingHom) ≫ ProjectiveMarks.front K) =
        Spec.map (CommRingCat.ofHom P.toRingHom) ≫ ProjectiveMarks.front K
      rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hRing]

end
end EPI.Incidence.Coble.FirstNormalNativeLine
