import EPIPaperISexticOriginalCobleDVRNativeX0Center

/-! Same relative first Coble native Rees arm, restricted to the actual
overlap with the identity arm. This is the original intersection of
the two opens, before the construction of the glued surface. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

abbrev originalCobleDVRNativeLeftArm :=
  Proj (reesAlgebra.grade (center (originalCobleDVRMarkedArc K v)))

abbrev originalCobleDVRNativeLeftProjection :
    originalCobleDVRNativeLeftArm K v ⟶ Spec (CommRingCat.of (Plane K)) :=
  BiranII.reesProjToBaseSpec (center (originalCobleDVRMarkedArc K v))

abbrev originalCobleDVRNativeBaseOverlap : Scheme.Opens (Spec (CommRingCat.of (Plane K))) :=
  (originalCobleDVRPlaneParameterization K) ⁻¹ᵁ (originalCobleDVRProjectiveCenter K v).support.compl

abbrev originalCobleDVRNativeReesOverlap : (originalCobleDVRNativeLeftArm K v).Opens :=
  (originalCobleDVRNativeLeftProjection K v) ⁻¹ᵁ originalCobleDVRNativeBaseOverlap K v

abbrev originalCobleDVRNativeOverlapProjection :
    (originalCobleDVRNativeReesOverlap K v).toScheme ⟶
      (originalCobleDVRNativeBaseOverlap K v).toScheme :=
  morphismRestrict (originalCobleDVRNativeLeftProjection K v) (originalCobleDVRNativeBaseOverlap K v)

abbrev originalCobleDVRNativeOverlapRight :
    (originalCobleDVRNativeReesOverlap K v).toScheme ⟶ Scheme.Opens.toScheme
      (X := originalCobleDVRPlane K) (originalCobleDVRProjectiveCenter K v).support.compl :=
  originalCobleDVRNativeOverlapProjection K v ≫
    morphismRestrict (originalCobleDVRPlaneParameterization K)
      (originalCobleDVRProjectiveCenter K v).support.compl

theorem originalCobleDVRNativeBaseOverlap_disjoint :
    Disjoint
      (originalCobleDVRNativeBaseOverlap K v : Set ↥(Spec (CommRingCat.of (Plane K))))
      (PrimeSpectrum.zeroLocus (center (originalCobleDVRMarkedArc K v) : Set (Plane K))) := by
  let A : CommRingCat := CommRingCat.of (Plane K)
  let B : Scheme := Spec A
  let P : Scheme := originalCobleDVRPlane K
  let a : B ⟶ P := originalCobleDVRPlaneParameterization K
  let I : P.IdealSheafData := originalCobleDVRProjectiveCenter K v
  let J : Ideal (Plane K) := center (originalCobleDVRMarkedArc K v)
  let W : B.affineOpens := ⟨⊤, isAffineOpen_top B⟩
  let L : Ideal Γ(B, ⊤) := (I.comap a).ideal W
  have hSupport : ((I.comap a).support : Set B) = a ⁻¹' (I.support : Set P) :=
    congrArg (fun Z : TopologicalSpace.Closeds B => (Z : Set B))
      (Scheme.IdealSheafData.support_comap I a)
  have hLocal : ((I.comap a).support : Set B) = B.zeroLocus (U := ⊤) L :=
    Set.ext fun x => Scheme.IdealSheafData.mem_support_iff_of_mem
      (I := I.comap a) (U := W) (show x ∈ W.val from Set.mem_univ x)
  let e : Plane K →+* Γ(B, ⊤) := (Scheme.ΓSpecIso A).inv.hom
  have hJ : e ⁻¹' (L : Set Γ(B, ⊤)) = (J : Set (Plane K)) :=
    congrArg (fun E : Ideal (Plane K) => (E : Set (Plane K)))
      (originalCobleDVRProjectiveCenter_X₀_ring K v)
  have hΓ : B.zeroLocus (U := ⊤) L = PrimeSpectrum.zeroLocus (J : Set (Plane K)) :=
    (AlgebraicGeometry.Spec_zeroLocus (R := A) (L : Set Γ(B, ⊤))).trans
      (congrArg PrimeSpectrum.zeroLocus hJ)
  have hSet : a ⁻¹' (I.support : Set P) = PrimeSpectrum.zeroLocus (J : Set (Plane K)) :=
    hSupport.symm.trans (hLocal.trans hΓ)
  change Disjoint (a ⁻¹' (I.support : Set P))ᶜ (PrimeSpectrum.zeroLocus (J : Set (Plane K)))
  rw [hSet]
  exact Set.disjoint_left.mpr fun _ hx hz => hx hz

theorem originalCobleDVRNativeOverlapProjection_isIso :
    IsIso (originalCobleDVRNativeOverlapProjection K v) := by
  let B : Scheme := Spec (CommRingCat.of (Plane K))
  let J : Ideal (Plane K) := center (originalCobleDVRMarkedArc K v)
  let U : B.Opens := originalCobleDVRNativeBaseOverlap K v
  have hRing : (reesAlgebra.gradeZeroEquiv J).toRingHom =
      algebraMap (Plane K) (reesAlgebra.grade J 0) :=
    RingHom.ext (reesAlgebra.gradeZeroEquiv_apply J)
  have hBase : BiranII.reesProjToBaseSpec J =
      Proj.toSpecCoeff (R := Plane K) (reesAlgebra.grade J) := by
    change Proj.toSpecZero (reesAlgebra.grade J) ≫
        Spec.map (CommRingCat.ofHom (reesAlgebra.gradeZeroEquiv J).toRingHom) =
      Proj.toSpecZero (reesAlgebra.grade J) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (Plane K) (reesAlgebra.grade J 0)))
    exact congrArg (fun f : Plane K →+* reesAlgebra.grade J 0 =>
      Proj.toSpecZero (reesAlgebra.grade J) ≫ Spec.map (CommRingCat.ofHom f)) hRing
  exact (congrArg (fun f : Proj (reesAlgebra.grade J) ⟶ B =>
    IsIso (morphismRestrict f U)) hBase).mpr
      (BiranII.OriginalAbsoluteFirstCenterOffSupportProj.actual_affine_rees_restrict_isIso_of_disjoint_zero_locus
        J U (originalCobleDVRNativeBaseOverlap_disjoint K v))

theorem originalCobleDVRNativeReesOverlap_left_isPullback :
    IsPullback (originalCobleDVRNativeOverlapProjection K v)
      ((originalCobleDVRNativeReesOverlap K v).ι) ((originalCobleDVRNativeBaseOverlap K v).ι)
      (originalCobleDVRNativeLeftProjection K v) :=
  isPullback_morphismRestrict (originalCobleDVRNativeLeftProjection K v)
    (originalCobleDVRNativeBaseOverlap K v)

theorem originalCobleDVRNativeReesOverlap_right_isPullback :
    let V : Scheme.Opens (originalCobleDVRPlane K) :=
      (originalCobleDVRProjectiveCenter K v).support.compl
    IsPullback (originalCobleDVRNativeOverlapProjection K v)
      (originalCobleDVRNativeOverlapRight K v)
      (morphismRestrict (originalCobleDVRPlaneParameterization K) V)
      (𝟙 (Scheme.Opens.toScheme (X := originalCobleDVRPlane K) V)) := by
  let _ : IsIso (originalCobleDVRNativeOverlapProjection K v) :=
    originalCobleDVRNativeOverlapProjection_isIso K v
  exact IsPullback.of_horiz_isIso ⟨(Category.comp_id (originalCobleDVRNativeOverlapRight K v)).symm⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
