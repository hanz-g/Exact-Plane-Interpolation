import EPIPaperIActualOriginalMarkedSexticToPlane
import EPIPaperIActualOriginalFirstFrontKernelConductor

/-! The actual common source chart D(V₀) ∩ D(Xᵢ) of the original
normalized sextic, including the same marked branches. The normalized
plane-front ratio map is the restriction of the already constructed
global marked morphism's exact form chart. Its true marked evaluation
kernel maps to the principal conductor generator on this chart, and
its square maps to the square of that same generator. -/
namespace EPI.Incidence.Coble.FirstNormalNativeConductor
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.FirstNormalNativeLine
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] (e : FieldOfDefinition →+* K)

abbrev originalFrontConductorOverlapDen (i : Fin 2) :=
  markedSexticForm K e 0 * (X i : MvPolynomial (Fin 2) K)
abbrev OriginalFrontConductorOverlap (i : Fin 2) :=
  Away (markedBinaryGrade K) (originalFrontConductorOverlapDen K e i)

def originalFrontConductorOverlapFromForm (i : Fin 2) :
    MarkedSexticFormChart K e 0 →ₐ[K] OriginalFrontConductorOverlap K e i :=
  { awayMap (markedBinaryGrade K) (ProjCoordinates.lin K i) rfl with
    commutes' := fun r => awayMap_algebraMap (𝒜 := markedBinaryGrade K)
      (ProjCoordinates.lin K i) rfl r }

def originalFrontConductorOverlapFromBinary (i : Fin 2) :
    ProjCoordinates.LocalizationAt K i →ₐ[K] OriginalFrontConductorOverlap K e i :=
  { awayMap (markedBinaryGrade K) (markedSexticForm_grade K e 0)
      (show originalFrontConductorOverlapDen K e i =
        (X i : MvPolynomial (Fin 2) K) * markedSexticForm K e 0 from mul_comm _ _) with
    commutes' := fun r => awayMap_algebraMap (𝒜 := markedBinaryGrade K)
      (markedSexticForm_grade K e 0)
      (show originalFrontConductorOverlapDen K e i =
        (X i : MvPolynomial (Fin 2) K) * markedSexticForm K e 0 from mul_comm _ _) r }

def originalFrontConductorOverlapPlaneMap (i : Fin 2) :
    MvPolynomial (Fin 2) K →ₐ[K] OriginalFrontConductorOverlap K e i :=
  (originalFrontConductorOverlapFromForm K e i).comp (markedSexticAffineCoordinates K e 0)

def originalFrontConductorOverlapDehom (i : Fin 2) :
    MvPolynomial (Fin 2) K →ₐ[K] OriginalFrontConductorOverlap K e i :=
  (originalFrontConductorOverlapFromBinary K e i).comp
    ((ProjCoordinates.normalized K i).comp (ProjCoordinates.dehom K i))

private def frontFraction (T : MvPolynomial (Fin 2) K)
    (hT : T ∈ markedBinaryGrade K 6) : MarkedSexticFormChart K e 0 :=
  Away.mk (markedBinaryGrade K) (markedSexticForm_grade K e 0) 1 T
    (by simpa only [one_smul] using hT)

private def binaryFractionSix (i : Fin 2) (T : MvPolynomial (Fin 2) K)
    (hT : T ∈ markedBinaryGrade K 6) : ProjCoordinates.LocalizationAt K i :=
  Away.mk (markedBinaryGrade K) (ProjCoordinates.lin K i) 6 T
    (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using hT)

private theorem overlap_dehom_six (i : Fin 2) (T : MvPolynomial (Fin 2) K)
    (hT : T ∈ markedBinaryGrade K 6) :
    originalFrontConductorOverlapDehom K e i T =
      originalFrontConductorOverlapFromBinary K e i (binaryFractionSix K i T hT) := by
  change originalFrontConductorOverlapFromBinary K e i
    ((ProjCoordinates.normalized K i).comp (ProjCoordinates.dehom K i) T) = _
  rw [ProjCoordinates.composite]
  have h := MvPolynomial.IsHomogeneous.aeval_awayXRatio
    ((mem_homogeneousSubmodule _ _).mp hT) i
  change aeval (TauCeti.MvPolynomial.awayXRatio (R := K) i) T = binaryFractionSix K i T hT at h
  exact congrArg (originalFrontConductorOverlapFromBinary K e i) h

private theorem overlap_left_val (i : Fin 2) (T : MvPolynomial (Fin 2) K)
    (hT : T ∈ markedBinaryGrade K 6) :
    (originalFrontConductorOverlapFromForm K e i (frontFraction K e T hT)).val =
      Localization.mk (T * X i)
        (⟨originalFrontConductorOverlapDen K e i,⟨1,pow_one _⟩⟩ :
          Submonoid.powers (originalFrontConductorOverlapDen K e i)) := by
  change (awayMap (markedBinaryGrade K) (ProjCoordinates.lin K i) rfl
    (frontFraction K e T hT)).val = _
  simp only [frontFraction,HomogeneousLocalization.awayMap_mk,Away.val_mk,pow_one]

private theorem overlap_right_val (i : Fin 2) (T : MvPolynomial (Fin 2) K)
    (hT : T ∈ markedBinaryGrade K 6) :
    (originalFrontConductorOverlapDehom K e i T).val =
      Localization.mk (T * (markedSexticForm K e 0)^6)
        (⟨(originalFrontConductorOverlapDen K e i)^6,⟨6,rfl⟩⟩ :
          Submonoid.powers (originalFrontConductorOverlapDen K e i)) := by
  rw [overlap_dehom_six K e i T hT]
  change (awayMap (markedBinaryGrade K) (markedSexticForm_grade K e 0)
    (show originalFrontConductorOverlapDen K e i =
      (X i : MvPolynomial (Fin 2) K) * markedSexticForm K e 0 from mul_comm _ _)
      (binaryFractionSix K i T hT)).val = _
  simp only [binaryFractionSix,HomogeneousLocalization.awayMap_mk,Away.val_mk]

private theorem overlap_mul_ratio (i : Fin 2) (T : MvPolynomial (Fin 2) K)
    (hT : T ∈ markedBinaryGrade K 6) :
    originalFrontConductorOverlapDehom K e i (markedSexticForm K e 0) *
      originalFrontConductorOverlapFromForm K e i (frontFraction K e T hT) =
      originalFrontConductorOverlapDehom K e i T := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul,
    overlap_right_val K e i _ (markedSexticForm_grade K e 0),
    overlap_left_val,overlap_right_val K e i T hT,Localization.mk_mul,
    Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul]
  unfold originalFrontConductorOverlapDen
  ring

private theorem overlap_pivot_dehom (i : Fin 2) :
    originalFrontConductorOverlapDehom K e i (X i) = 1 := by
  change originalFrontConductorOverlapFromBinary K e i
    (ProjCoordinates.normalized K i (ProjCoordinates.dehom K i (X i))) = _
  rw [ProjCoordinates.dehom_pivot,map_one,map_one]

private theorem overlap_front_unit (i : Fin 2) :
    IsUnit (originalFrontConductorOverlapDehom K e i (markedSexticForm K e 0)) := by
  have hX : (X i : MvPolynomial (Fin 2) K)^6 ∈ markedBinaryGrade K 6 := by
    simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using SetLike.pow_mem_graded 6 (ProjCoordinates.lin K i)
  let S := OriginalFrontConductorOverlap K e i
  let D : MvPolynomial (Fin 2) K →ₐ[K] S := originalFrontConductorOverlapDehom K e i
  let u : S := D (markedSexticForm K e 0)
  let v : S := originalFrontConductorOverlapFromForm K e i (frontFraction K e ((X i)^6) hX)
  have hmul : u * v = D ((X i)^6) := overlap_mul_ratio K e i _ hX
  have hpow : D ((X i)^6) = (D (X i))^6 := map_pow D _ _
  have hD : D ((X i)^6) = 1 := hpow.trans
    ((congrArg (fun t : S => t^6) (overlap_pivot_dehom K e i)).trans (one_pow 6))
  have huv : u * v = 1 := hmul.trans hD
  exact ⟨⟨u,v,huv,(mul_comm v u).trans huv⟩,rfl⟩

private theorem overlap_homogeneous_read (i : Fin 2) {d : ℕ}
    (T : MvPolynomial (Fin 3) K) (hT : T.IsHomogeneous d) :
    originalFrontConductorOverlapDehom K e i (EPI.Incidence.Image.pull (point e) T) =
      (originalFrontConductorOverlapDehom K e i (markedSexticForm K e 0))^d *
        originalFrontConductorOverlapPlaneMap K e i (Coble.affine T) := by
  let D := originalFrontConductorOverlapDehom K e i
  let φ := originalFrontConductorOverlapPlaneMap K e i
  let f := D.comp (EPI.Incidence.Image.pull (point e))
  let g := φ.comp Coble.affine
  let u := D (markedSexticForm K e 0)
  have hVec : (fun j => f (X j)) = fun j => u * g (X j) := by
    funext j
    induction j using Fin.succAboveCases (0 : Fin 3) with
    | x =>
      change D (EPI.Incidence.Image.pull (point e) (X 0)) = u * φ (Coble.affine (X 0))
      rw [EPI.Incidence.Image.pull_X,show Coble.affine (X (0 : Fin 3) : MvPolynomial (Fin 3) K) = 1 by simp [Coble.affine],
        map_one,mul_one]
    | p k =>
      have hFree : Coble.affine (X ((0 : Fin 3).succAbove k) : MvPolynomial (Fin 3) K) = X k := by
        fin_cases k
        · change Coble.affine (X (1 : Fin 3) : MvPolynomial (Fin 3) K) = X (0 : Fin 2)
          simp [Coble.affine]
        · change Coble.affine (X (2 : Fin 3) : MvPolynomial (Fin 3) K) = X (1 : Fin 2)
          simp [Coble.affine]
      change D (EPI.Incidence.Image.pull (point e) (X ((0 : Fin 3).succAbove k))) =
        u * φ (Coble.affine (X ((0 : Fin 3).succAbove k)))
      rw [EPI.Incidence.Image.pull_X,hFree]
      change D (markedSexticForm K e ((0 : Fin 3).succAbove k)) =
        u * originalFrontConductorOverlapFromForm K e i
          (markedSexticAffineCoordinates K e 0 (X k))
      rw [markedSexticAffineCoordinates,aeval_X]
      exact (overlap_mul_ratio K e i _ (markedSexticForm_grade K e ((0 : Fin 3).succAbove k))).symm
  have hf : f = aeval (fun j => f (X j)) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [aeval_X]
  have hg : g = aeval (fun j => g (X j)) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [aeval_X]
  change f T = u^d * g T
  calc
    f T = (aeval (fun j => f (X j))) T := DFunLike.congr_fun hf T
    _ = u^d * (aeval (fun j => g (X j))) T := by
      change eval₂Hom (algebraMap K (OriginalFrontConductorOverlap K e i))
        (fun j => f (X j)) T = u^d *
          eval₂Hom (algebraMap K (OriginalFrontConductorOverlap K e i)) (fun j => g (X j)) T
      rw [hVec]
      exact hT.eval₂_const_mul (algebraMap K (OriginalFrontConductorOverlap K e i))
        (fun j => g (X j)) u
    _ = u^d * g T := congrArg (u^d * ·) (DFunLike.congr_fun hg T).symm

/-- The literal original center evaluation kernel maps to the principal
conductor equation on the full actual front/binary common chart, not
only on the old off-center plain chart. -/
theorem actual_original_first_front_overlap_conductor_ideal
    (Q : NormalBase.Quartics (point e)) (i : Fin 2) :
    Ideal.map (originalFrontConductorOverlapPlaneMap K e i).toRingHom
      (RingHom.ker (ProjectiveMarks.readings (specialList e))) =
    Ideal.span (Set.singleton (originalFrontConductorOverlapDehom K e i
      (EPI.Incidence.Image.conductor (point e)))) := by
  let φ := originalFrontConductorOverlapPlaneMap K e i
  let D := originalFrontConductorOverlapDehom K e i
  let u := D (markedSexticForm K e 0)
  let q := D (EPI.Incidence.Image.conductor (point e))
  let I := RingHom.ker (ProjectiveMarks.readings (specialList e))
  let B := Ideal.span (Set.singleton q)
  have hu : IsUnit u := overlap_front_unit K e i
  change Ideal.map φ.toRingHom I = B
  refine le_antisymm ?_ ?_
  · apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change φ p ∈ B
    obtain ⟨T,hT,hA⟩ := Coble.lift_form (f := p) (le_refl p.totalDegree)
    have hm : Coble.affine T ∈ I := hA.symm ▸ hp
    obtain ⟨r,hr⟩ := actual_original_first_front_kernel_homogeneous_pull_conductor_dvd K e hT hm
    have hV := overlap_homogeneous_read K e i T hT
    change D (EPI.Incidence.Image.pull (point e) T) = u^p.totalDegree * φ (Coble.affine T) at hV
    rw [hr,map_mul,hA] at hV
    have hMem : q * D r ∈ B := Ideal.mul_mem_right (D r) B (Ideal.mem_span_singleton_self q)
    exact (B.unit_mul_mem_iff_mem (hu.pow p.totalDegree)).mp (hV ▸ hMem)
  · apply Ideal.span_le.mpr
    intro x hx
    have hq : x = q := Set.mem_singleton_iff.mp hx
    subst x
    obtain ⟨hT,hA,hPull⟩ := actual_original_first_front_kernel_conductor_quartic K e Q i
    have hp : Coble.affine (Q.forms i i) ∈ I := hA
    have hMem : φ (Coble.affine (Q.forms i i)) ∈ Ideal.map φ.toRingHom I :=
      Ideal.mem_map_of_mem φ.toRingHom hp
    have hV := overlap_homogeneous_read K e i (Q.forms i i) hT
    change D (EPI.Incidence.Image.pull (point e) (Q.forms i i)) =
      u^4 * φ (Coble.affine (Q.forms i i)) at hV
    rw [hPull,map_mul,map_pow,show D (X i) = 1 from overlap_pivot_dehom K e i,one_pow,mul_one] at hV
    change D (EPI.Incidence.Image.conductor (point e)) ∈ Ideal.map φ.toRingHom I
    rw [hV]
    exact Ideal.mul_mem_left (Ideal.map φ.toRingHom I) (u^4) hMem

theorem actual_original_first_front_overlap_conductor_square_ideal
    (Q : NormalBase.Quartics (point e)) (i : Fin 2) :
    Ideal.map (originalFrontConductorOverlapPlaneMap K e i).toRingHom
      ((RingHom.ker (ProjectiveMarks.readings (specialList e)))^2) =
    Ideal.span (Set.singleton (originalFrontConductorOverlapDehom K e i
      (EPI.Incidence.Image.conductor (point e)^2))) := by
  rw [Ideal.map_pow,actual_original_first_front_overlap_conductor_ideal K e Q i]
  let S := OriginalFrontConductorOverlap K e i
  let D : MvPolynomial (Fin 2) K →ₐ[K] S := originalFrontConductorOverlapDehom K e i
  let z : S := D (EPI.Incidence.Image.conductor (point e))
  change (Ideal.span (Set.singleton z))^2 =
    Ideal.span (Set.singleton (D (EPI.Incidence.Image.conductor (point e)^2)))
  have hPow : (Ideal.span (Set.singleton z))^2 = Ideal.span (Set.singleton (z^2)) :=
    Ideal.span_singleton_pow z 2
  exact hPow.trans (congrArg (fun a : S => Ideal.span (Set.singleton a))
    (map_pow D (EPI.Incidence.Image.conductor (point e)) 2).symm)


/-- The common affine source is the actual same open in the binary
normalization, read through either original arrow. Its plane image is
the actual front chart of the original globally glued sextic map. -/
theorem actual_original_first_front_overlap_scheme_arrows [CharZero K]
    (i : Fin 2) :
    Spec.map (CommRingCat.ofHom (originalFrontConductorOverlapFromForm K e i).toRingHom) ≫
      markedSexticSourceChart K e 0 =
    Spec.map (CommRingCat.ofHom (originalFrontConductorOverlapFromBinary K e i).toRingHom) ≫
      Proj.awayι (markedBinaryGrade K) (X i) (ProjCoordinates.lin K i) Nat.one_pos ∧
    (Spec.map (CommRingCat.ofHom (originalFrontConductorOverlapFromForm K e i).toRingHom) ≫
      markedSexticSourceChart K e 0) ≫ actualOriginalMarkedSexticToPlane K e =
    Spec.map (CommRingCat.ofHom (originalFrontConductorOverlapPlaneMap K e i).toRingHom) ≫
      ProjectiveMarks.front K := by
  let w := Proj.awayι (markedBinaryGrade K) (originalFrontConductorOverlapDen K e i)
    (SetLike.mul_mem_graded (markedSexticForm_grade K e 0) (ProjCoordinates.lin K i))
    (by decide : 0 < (6+1 : ℕ))
  have hL :
      Spec.map (CommRingCat.ofHom (originalFrontConductorOverlapFromForm K e i).toRingHom) ≫
        markedSexticSourceChart K e 0 = w :=
    Proj.SpecMap_awayMap_awayι (markedBinaryGrade K) (markedSexticForm_grade K e 0)
      (by decide : 0 < 6) (ProjCoordinates.lin K i) rfl
  have hR :
      Spec.map (CommRingCat.ofHom (originalFrontConductorOverlapFromBinary K e i).toRingHom) ≫
        Proj.awayι (markedBinaryGrade K) (X i) (ProjCoordinates.lin K i) Nat.one_pos = w :=
    Proj.SpecMap_awayMap_awayι (markedBinaryGrade K) (ProjCoordinates.lin K i)
      Nat.one_pos (markedSexticForm_grade K e 0)
      (show originalFrontConductorOverlapDen K e i =
        (X i : MvPolynomial (Fin 2) K) * markedSexticForm K e 0 from mul_comm _ _)
  refine ⟨hL.trans hR.symm,?_⟩
  rw [Category.assoc,actual_original_marked_sextic_to_plane_chart K e 0]
  change Spec.map (CommRingCat.ofHom (originalFrontConductorOverlapFromForm K e i).toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (markedSexticAffineCoordinates K e 0).toRingHom) ≫ ProjectiveMarks.front K) =
    _
  rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  rfl

end
end EPI.Incidence.Coble.FirstNormalNativeConductor
