import EPIPaperIActualOriginalMarkedPairFrontOverlap
import EPIPaperIActualOriginalFirstGlobalConductorSquareIdeal
import EPIPaperIActualOriginalFirstConductorSquareLine

/-! The quadratic branch-pair ideal of the individual original marked
point is the same native global ideal on the normalization. Both
standard binary charts, including infinity and both actual branches,
are retained. -/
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
variable (K : Type u) [Field K] (e : FieldOfDefinition →+* K)

abbrev actualOriginalMarkedPairIdeal (j : Ten) :
    (ProjCoordinates.space K 1).IdealSheafData :=
  Hypersurface.ideal (NormalBase.pair_deg (point e) j)

private theorem pair_basicOpen_pull (j : Ten) (i : Fin 2) :
    ProjCoordinates.inclusion K i ⁻¹ᵁ
      Proj.basicOpen (markedBinaryGrade K) (actualOriginalMarkedPairForm K e j) =
      PrimeSpectrum.basicOpen
        (ProjCoordinates.dehom K i (actualOriginalMarkedPairForm K e j)) := by
  let F := actualOriginalMarkedPairForm K e j
  have hF : F.IsHomogeneous 2 := NormalBase.pair_deg (point e) j
  have hGrade : F ∈ markedBinaryGrade K 2 := (mem_homogeneousSubmodule _ _).mpr hF
  let a := Away.isLocalizationElem (ProjCoordinates.lin K i) hGrade
  have hn : ProjCoordinates.normalized K i (ProjCoordinates.dehom K i F) = a := by
    rw [← AlgHom.comp_apply,ProjCoordinates.composite]
    change aeval (TauCeti.MvPolynomial.awayXRatio (R:=K) i) F = _
    simpa only [a,Away.isLocalizationElem,pow_one] using
      MvPolynomial.IsHomogeneous.aeval_awayXRatio hF i
  have hRead : ProjCoordinates.affineRead K i a = ProjCoordinates.dehom K i F := by
    rw [← hn]
    exact DFunLike.congr_fun (ProjCoordinates.read_normalized K i) (ProjCoordinates.dehom K i F)
  change ProjCoordinates.inclusion K i ⁻¹ᵁ Proj.basicOpen (markedBinaryGrade K) F =
    PrimeSpectrum.basicOpen (ProjCoordinates.dehom K i F)
  rw [ProjCoordinates.inclusion,Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (ProjCoordinates.lin K i) Nat.one_pos hGrade (by decide : 0 < 2)]
  ext y
  change ProjCoordinates.affineRead K i a ∉ y.asIdeal ↔
    ProjCoordinates.dehom K i F ∉ y.asIdeal
  rw [hRead]

theorem actual_original_marked_pair_support_compl (j : Ten) :
    (actualOriginalMarkedPairIdeal K e j).support.compl =
      Proj.basicOpen (markedBinaryGrade K) (actualOriginalMarkedPairForm K e j) := by
  ext x
  obtain ⟨i,y,rfl⟩ := ProjCoordinates.covered x
  change y ∈ ProjCoordinates.inclusion K i ⁻¹ᵁ
      (actualOriginalMarkedPairIdeal K e j).support.compl ↔
    y ∈ ProjCoordinates.inclusion K i ⁻¹ᵁ
      Proj.basicOpen (markedBinaryGrade K) (actualOriginalMarkedPairForm K e j)
  rw [← compl_support_comap,
    show (actualOriginalMarkedPairIdeal K e j).comap (ProjCoordinates.inclusion K i) =
        Hypersurface.localIdeal (actualOriginalMarkedPairForm K e j) i from
      Hypersurface.restrict (NormalBase.pair_deg (point e) j) i,
    Hypersurface.localIdeal,Saturation.open_spec,pair_basicOpen_pull K e j i]

variable [CharZero K]

theorem actual_original_marked_pair_front_overlap_scheme (j : Ten) (i : Fin 2) :
    let f := Spec.map (CommRingCat.ofHom (originalFrontConductorOverlapFromForm K e i).toRingHom) ≫
      markedSexticSourceChart K e 0
    (((markedPoint (specialList e j)).ker).comap (actualOriginalMarkedSexticToPlane K e)).comap f =
      (actualOriginalMarkedPairIdeal K e j).comap f := by
  let f := Spec.map (CommRingCat.ofHom (originalFrontConductorOverlapFromForm K e i).toRingHom) ≫
    markedSexticSourceChart K e 0
  let φ := originalFrontConductorOverlapPlaneMap K e i
  let R := originalFrontConductorOverlapFromBinary K e i
  let ψ := R.comp (ProjCoordinates.normalized K i)
  let D := originalFrontConductorOverlapDehom K e i
  let ν := actualOriginalMarkedSexticToPlane K e
  let H := actualOriginalMarkedPairIdeal K e j
  let C := (markedPoint (specialList e j)).ker
  let F := actualOriginalMarkedPairForm K e j
  obtain ⟨hSource,hPlane⟩ := actual_original_first_front_overlap_scheme_arrows K e i
  have hν : f ≫ ν = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ProjectiveMarks.front K := hPlane
  have hc : IsClosedImmersion (atMark (specialList e j) ≫ ProjectiveMarks.front K) :=
    ProjectiveMarks.closed_point _
  have hL : (C.comap ν).comap f =
      BlowCenter.sheaf (Ideal.map φ.toRingHom (ProjectiveMarks.pointIdeal (specialList e j))) := by
    rw [← comap_comp,hν,comap_comp]
    change ((atMark (specialList e j) ≫ ProjectiveMarks.front K).ker.comap (ProjectiveMarks.front K)).comap
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) = _
    rw [ProjectiveMarks.pull_kernel,BlowCenter.point_formula,← ProjectiveMarks.generators_eq,
      BlowCenter.pull_spec]
  have hL' : (C.comap ν).comap f = BlowCenter.sheaf (Ideal.span ({D F} : Set _)) :=
    hL.trans (congrArg BlowCenter.sheaf
      (actual_original_marked_pair_front_overlap_ideal K e (NormalBase.quartics e) i j))
  have hRead : ψ.toRingHom.comp (ProjCoordinates.affineRead K i) = R.toRingHom := by
    apply RingHom.ext
    intro z
    change R (ProjCoordinates.normalized K i (ProjCoordinates.affineRead K i z)) = R z
    exact congrArg R (DFunLike.congr_fun (ProjCoordinates.normalized_read K i) z)
  have hBinary : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ ProjCoordinates.inclusion K i = f := by
    change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (ProjCoordinates.affineRead K i)) ≫
        Proj.awayι (markedBinaryGrade K) (X i) (ProjCoordinates.lin K i) Nat.one_pos) = f
    rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hRead]
    exact hSource.symm
  have hR : H.comap f = BlowCenter.sheaf (Ideal.span ({D F} : Set _)) := by
    rw [← hBinary,comap_comp,
      show H.comap (ProjCoordinates.inclusion K i) =
        Hypersurface.localIdeal F i from Hypersurface.restrict (NormalBase.pair_deg (point e) j) i]
    change (Hypersurface.principal (ProjCoordinates.dehom K i F)).comap
        (Spec.map (CommRingCat.ofHom ψ.toRingHom)) = _
    rw [Hypersurface.pull]
    rfl
  exact hL'.trans hR.symm

/-- The actual individual marked point ideal extended to the complete
binary normalization, not just away from other marked points. -/
theorem actual_original_marked_pair_global_ideal (j : Ten) :
    ((markedPoint (specialList e j)).ker).comap (actualOriginalMarkedSexticToPlane K e) =
      actualOriginalMarkedPairIdeal K e j := by
  let ν := actualOriginalMarkedSexticToPlane K e
  let P := ((markedPoint (specialList e j)).ker).comap ν
  let H := actualOriginalMarkedPairIdeal K e j
  let U := markedSexticSourceOpen K e 0
  have hFactor : Image.conductor (point e) =
      actualOriginalMarkedPairForm K e j * Image.remainder (point e) (ordered j) :=
    Image.remainder_identity (point e) (ordered j)
  have hLe : Proj.basicOpen (markedBinaryGrade K) (Image.conductor (point e)) ≤
      Proj.basicOpen (markedBinaryGrade K) (actualOriginalMarkedPairForm K e j) := by
    rw [hFactor,Proj.basicOpen_mul]
    exact inf_le_left
  have hAll : U ⊔ H.support.compl = ⊤ := by
    rw [show H.support.compl = Proj.basicOpen (markedBinaryGrade K)
        (actualOriginalMarkedPairForm K e j) from actual_original_marked_pair_support_compl K e j]
    apply top_unique
    exact (actual_original_first_front_conductor_cover K e).symm.le.trans (sup_le_sup_left hLe U)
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
    · exact actual_original_marked_pair_front_overlap_scheme K e j i
  · have hH : x ∈ H.support.compl := by
      have hx' : x ∈ U ⊔ H.support.compl := by rw [hAll]; trivial
      rcases Opens.mem_sup.mp hx' with hz|hz
      · exact False.elim (hx hz)
      · exact hz
    have hP : x ∈ P.support.compl := by
      change x ∉ P.support
      intro hp
      change x ∈ (((markedPoint (specialList e j)).ker).comap ν).support at hp
      rw [support_comap] at hp
      change ν x ∈ ((markedPoint (specialList e j)).ker.support : Set (ProjectiveMarks.Plane K)) at hp
      rw [Scheme.Hom.support_ker,
        (markedPoint (specialList e j)).isClosedEmbedding.isClosed_range.closure_eq] at hp
      obtain ⟨y,hy⟩ := hp
      have hFront : ν x ∈ (ProjectiveMarks.front K).opensRange :=
        ⟨atMark (specialList e j) y,hy⟩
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
    · have h1 : P.comap W.ι = ⊤ := (comap_eq_top_iff P W.ι).mpr
        (top_unique fun z _ => z.2.1)
      have h2 : H.comap W.ι = ⊤ := (comap_eq_top_iff H W.ι).mpr
        (top_unique fun z _ => z.2.2)
      exact h1.trans h2.symm

section SameOriginalNormalization
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.LocalDisk
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {V : LocalDisk.Cover Y s}

theorem actual_original_marked_pair_exceptional_comap
    (E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hν : (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
      actualOriginalMarkedSexticToPlane K e) (j : Ten) :
    (ExceptionalWeight.point (specialList e) j).comap
      (E.inv ≫ (FiberEquation.center V).subschemeι) =
        actualOriginalMarkedPairIdeal K e j := by
  rw [ExceptionalWeight.point,← comap_comp,hν]
  exact actual_original_marked_pair_global_ideal K e j

end SameOriginalNormalization
end
end EPI.Incidence.Coble.FirstNormalNativeConductor
