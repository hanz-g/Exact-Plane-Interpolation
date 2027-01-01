import EPIPaperIActualOriginalFirstFrontOverlapConductorScheme
import EPIPaperIActualOriginalFirstFrontConductorCover
import EPIPaperIActualOriginalMarkedSexticPlaneSectionRatios
import EPIPaperIActualOriginalFirstSexticNormalizedPlaneMap

/-! The actual marked sextic morphism pulls the square of the literal
original centre ideal to the native binary conductor-square ideal.
At a point of D(V₀) use the actual common D(V₀)∩D(Xᵢ) chart. At every
point outside D(V₀) both ideals are units on their common support
complement, by the actual front preimage and conductor cover. -/
namespace EPI.Incidence.Coble.FirstNormalNativeConductor
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.FirstNormalNativeLine
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] (e : FieldOfDefinition →+* K)

omit [CharZero K] in
private theorem conductor_square_basicOpen_pull (i : Fin 2) :
    ProjCoordinates.inclusion K i ⁻¹ᵁ
      Proj.basicOpen (markedBinaryGrade K) (EPI.Incidence.Image.conductor (point e)^2) =
      PrimeSpectrum.basicOpen
        (ProjCoordinates.dehom K i (EPI.Incidence.Image.conductor (point e)^2)) := by
  let F := EPI.Incidence.Image.conductor (point e)^2
  have hF : F.IsHomogeneous 40 := actual_original_first_conductor_square_hom K e
  have hGrade : F ∈ markedBinaryGrade K 40 :=
    (mem_homogeneousSubmodule _ _).mpr hF
  let a := Away.isLocalizationElem (ProjCoordinates.lin K i) hGrade
  have hn : ProjCoordinates.normalized K i (ProjCoordinates.dehom K i F) = a := by
    rw [← AlgHom.comp_apply,ProjCoordinates.composite]
    change aeval (TauCeti.MvPolynomial.awayXRatio (R := K) i) F = _
    simpa only [a,Away.isLocalizationElem,pow_one] using
      MvPolynomial.IsHomogeneous.aeval_awayXRatio hF i
  have hRead : ProjCoordinates.affineRead K i a = ProjCoordinates.dehom K i F := by
    rw [← hn]
    exact DFunLike.congr_fun (ProjCoordinates.read_normalized K i) (ProjCoordinates.dehom K i F)
  change ProjCoordinates.inclusion K i ⁻¹ᵁ Proj.basicOpen (markedBinaryGrade K) F =
    PrimeSpectrum.basicOpen (ProjCoordinates.dehom K i F)
  rw [ProjCoordinates.inclusion,Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (ProjCoordinates.lin K i) Nat.one_pos hGrade (by decide : 0 < 40)]
  ext y
  change ProjCoordinates.affineRead K i a ∉ y.asIdeal ↔
    ProjCoordinates.dehom K i F ∉ y.asIdeal
  rw [hRead]

omit [CharZero K] in
/-- The true support complement of the literal native conductor square
on the chosen binary projective normalization. -/
theorem actual_original_first_conductor_square_support_compl :
    (originalFirstConductorSquareIdeal K e).support.compl =
      Proj.basicOpen (markedBinaryGrade K) (EPI.Incidence.Image.conductor (point e)) := by
  rw [← Proj.basicOpen_pow (markedBinaryGrade K) (EPI.Incidence.Image.conductor (point e)) 2
    (by decide : 0 < (2 : ℕ))]
  ext x
  obtain ⟨i,y,rfl⟩ := ProjCoordinates.covered x
  change y ∈ ProjCoordinates.inclusion K i ⁻¹ᵁ
      (originalFirstConductorSquareIdeal K e).support.compl ↔
    y ∈ ProjCoordinates.inclusion K i ⁻¹ᵁ
      Proj.basicOpen (markedBinaryGrade K) (EPI.Incidence.Image.conductor (point e)^2)
  rw [← compl_support_comap,
    show (originalFirstConductorSquareIdeal K e).comap (ProjCoordinates.inclusion K i) =
      Hypersurface.localIdeal (EPI.Incidence.Image.conductor (point e)^2) i from
      Hypersurface.restrict (actual_original_first_conductor_square_hom K e) i,
    Hypersurface.localIdeal,Saturation.open_spec,conductor_square_basicOpen_pull K e]

private theorem original_special_separated : Separated (specialList e) := by
  intro i j hij
  have hn : specialList e i ≠ specialList e j := by
    intro h
    exact hij (sites_injective e (Prod.ext (congrFun h 0) (congrFun h 1)))
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hn
  exact ⟨b,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hb.symm)⟩

/-- Exact same original centre square, globally on the actual binary
normalization of the original marked sextic morphism. -/
theorem actual_original_first_global_conductor_square_ideal :
    ((centre (specialList e)).comap (actualOriginalMarkedSexticToPlane K e))^2 =
      originalFirstConductorSquareIdeal K e := by
  have d : Separated (specialList e) := original_special_separated K e
  let ν := actualOriginalMarkedSexticToPlane K e
  let C := centre (specialList e)
  let P := (C.comap ν)^2
  let H := originalFirstConductorSquareIdeal K e
  let U := markedSexticSourceOpen K e 0
  have hAll : U ⊔ H.support.compl = ⊤ := by
    rw [show H.support.compl =
      Proj.basicOpen (markedBinaryGrade K) (EPI.Incidence.Image.conductor (point e)) from
        actual_original_first_conductor_square_support_compl K e]
    exact actual_original_first_front_conductor_cover K e
  change P = H
  apply ExceptionalWeight.equal_locally
  intro x
  by_cases hx : x ∈ U
  · obtain ⟨i,y,hy⟩ := ProjCoordinates.covered x
    have hXi : x ∈ Proj.basicOpen (markedBinaryGrade K) (X i) := by
      rw [← ProjCoordinates.inclusion_range K i]
      exact ⟨y,hy⟩
    let f := Spec.map (CommRingCat.ofHom (originalFrontConductorOverlapFromForm K e i).toRingHom) ≫
      markedSexticSourceChart K e 0
    let w := Proj.awayι (markedBinaryGrade K) (originalFrontConductorOverlapDen K e i)
      (SetLike.mul_mem_graded (markedSexticForm_grade K e 0) (ProjCoordinates.lin K i))
      (by decide : 0 < (6+1 : ℕ))
    have hf : f = w :=
      Proj.SpecMap_awayMap_awayι (markedBinaryGrade K) (markedSexticForm_grade K e 0)
        (by decide : 0 < 6) (ProjCoordinates.lin K i) rfl
    let : IsOpenImmersion f := hf.symm ▸ (inferInstance : IsOpenImmersion w)
    refine ⟨_,f,inferInstance,?_,?_⟩
    · have hRange : Set.range f = Set.range w := congrArg
        (fun a : Spec (CommRingCat.of (OriginalFrontConductorOverlap K e i)) ⟶
          Proj (markedBinaryGrade K) => Set.range a) hf
      rw [hRange]
      change x ∈ w.opensRange
      rw [show w.opensRange = Proj.basicOpen (markedBinaryGrade K)
          (originalFrontConductorOverlapDen K e i) from Proj.opensRange_awayι _ _ _ _,
        originalFrontConductorOverlapDen,Proj.basicOpen_mul]
      exact ⟨hx,hXi⟩
    · exact actual_original_first_front_overlap_conductor_square_scheme K e d
        (NormalBase.quartics e) i
  · have hH : x ∈ H.support.compl := by
      have hx' : x ∈ U ⊔ H.support.compl := by rw [hAll]; trivial
      rcases Opens.mem_sup.mp hx' with hz|hz
      · exact False.elim (hx hz)
      · exact hz
    have hP : x ∈ P.support.compl := by
      change x ∉ P.support
      intro hp
      change x ∈ ((C.comap ν)^2).support at hp
      rw [support_pow _ 2 (by decide),support_comap] at hp
      have hp' : ν x ∈ (C.support : Set (ProjectiveMarks.Plane K)) := hp
      rw [show (C.support : Set (ProjectiveMarks.Plane K)) =
        ⋃ j, Set.range (markedPoint (specialList e j)) from ProjectiveMarks.support d] at hp'
      obtain ⟨j,y,hy⟩ := Set.mem_iUnion.mp hp'
      have hFront : ν x ∈ (ProjectiveMarks.front K).opensRange := by
        refine ⟨atMark (specialList e j) y,?_⟩
        exact hy
      have hTarget : ν x ∈ markedTargetPlaneOpen K (0 : Fin 3) := by
        change ν x ∈ Proj.basicOpen (ProjCoordinates.graded K 2) (X (0 : Fin 3))
        rw [← ProjCoordinates.inclusion_range K (0 : Fin 3)]
        exact hFront
      have hSource : x ∈ ν ⁻¹ᵁ markedTargetPlaneOpen K (0 : Fin 3) := hTarget
      rw [show ν ⁻¹ᵁ markedTargetPlaneOpen K (0 : Fin 3) = U from
        actual_original_marked_sextic_to_plane_full_preimage K e 0] at hSource
      exact hx hSource
    let W : (Proj (markedBinaryGrade K)).Opens := P.support.compl ⊓ H.support.compl
    have hw : x ∈ W := ⟨hP,hH⟩
    refine ⟨_,W.ι,inferInstance,?_,?_⟩
    · rw [Scheme.Opens.range_ι]
      exact hw
    · have h1 : P.comap W.ι = ⊤ := (comap_eq_top_iff P W.ι).mpr (by
        apply top_unique
        intro z _
        exact z.2.1)
      have h2 : H.comap W.ι = ⊤ := (comap_eq_top_iff H W.ι).mpr (by
        apply top_unique
        intro z _
        exact z.2.2)
      exact h1.trans h2.symm

section SameOriginalNormalization
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.LocalDisk
variable [IsAlgClosed K]
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {V : LocalDisk.Cover Y s} {W : Ten → Fin 2 → PowerSeries K}

omit [IsAlgClosed K] in
/-- Pull back the actual old J exceptional weight along the SAME
supplied normalization with the actual original plane-map identity. -/
theorem actual_original_first_J_weight_conductor_square_comap
    (E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hν : (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
      actualOriginalMarkedSexticToPlane K e) :
    (ExceptionalWeight.weight (specialList e) (ordersOf EPI.Incidence.Coble.J)).comap
      (E.inv ≫ (FiberEquation.center V).subschemeι) =
        originalFirstConductorSquareIdeal K e := by
  rw [actual_original_first_J_weight_is_center_comap_square K (specialList e)
      (original_special_separated K e),comap_pow,← comap_comp,hν]
  exact actual_original_first_global_conductor_square_ideal K e

/-- The actual original Complete data provide this same marked
normalization, including its actual ground and plane-map identities. -/
theorem actual_original_first_normalized_J_conductor_square
    (a : FiberEquation.Complete V W) (b : ProperBridge.Complete V) :
    ∃ E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1,
      E.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V ∧
      (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
        actualOriginalMarkedSexticToPlane K e ∧
      (ExceptionalWeight.weight (specialList e) (ordersOf EPI.Incidence.Coble.J)).comap
        (E.inv ≫ (FiberEquation.center V).subschemeι) =
          originalFirstConductorSquareIdeal K e := by
  obtain ⟨E,hGround,hν⟩ := actual_original_first_sextic_normalized_plane_map K a b
  exact ⟨E,hGround,hν,actual_original_first_J_weight_conductor_square_comap K e E hν⟩

end SameOriginalNormalization
end
end EPI.Incidence.Coble.FirstNormalNativeConductor
