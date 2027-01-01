import EPIPaperIActualOriginalMarkedFrontParameterComposite
import EPI.SeamCurveFieldProjective
import EPI.SeamProperResult

/-! The very same original strict sextic, in its old marked X, admits
the normalization with the literal degree-six map to its old plane.
Use the original CurveField.compatible front sheet and the original
proper normalization; the actual native equality on that nonempty
open determines the map to the separated plane. No arbitrary choice
of another sextic or unmarked parameter map is made. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.ParameterOpen
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {V : LocalDisk.Cover Y s} {W : Ten → Fin 2 → PowerSeries K}

/-- The stronger choice of normalization from the actual original
Complete data, with the literal plane-map comparison and the ground
readback. This supplies the SAME E usable by the native restriction LES
and the conductor-square comparison. -/
theorem actual_original_first_sextic_normalized_plane_map
    (a : FiberEquation.Complete V W) (b : ProperBridge.Complete V) :
    ∃ E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1,
      E.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V ∧
      (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
        actualOriginalMarkedSexticToPlane K e := by
  obtain ⟨_,r,_⟩ := b
  let Q := NormalBase.quartics e
  obtain ⟨j,t,hFront,hNonempty,hOpen,hReal,E₀,⟨hGround,hChart⟩,_⟩ :=
    CurveField.compatible a r Q
  let E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1 :=
    E₀ ≪≫ ProperBridge.centerProj r Q
  have hE : E.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V := by
    change (E₀ ≪≫ ProperBridge.centerProj r Q).hom ≫ ProjCoordinates.ground K 1 = _
    rw [Iso.trans_hom,Category.assoc,ProperBridge.center_base,hGround]
  have hOn :
      t ≫ E.hom =
        LineScheme.pull (LineScheme.invCoord j.2.val Q j.1) ≫ ProjCoordinates.standard K j.1 := by
    calc
      _ = (t ≫ E₀.hom) ≫ (ProperBridge.centerProj r Q).hom := by
        change t ≫ (E₀ ≪≫ ProperBridge.centerProj r Q).hom = _
        rw [Iso.trans_hom,Category.assoc]
      _ = LineScheme.includePiece r Q j ≫ (ProperBridge.centerProj r Q).hom :=
        congrArg (fun f => f ≫ (ProperBridge.centerProj r Q).hom) hChart
      _ = (LineScheme.includePiece r Q j ≫ (LineScheme.normalization r Q).hom) ≫
          ProjCoordinates.canonical K := by
        rw [ProperBridge.centerProj,Iso.trans_hom,asIso_hom,Category.assoc]
      _ = LineScheme.localMap Q j ≫ ProjCoordinates.canonical K :=
        congrArg (fun f => f ≫ ProjCoordinates.canonical K) (LineScheme.on_piece r Q j)
      _ = _ := by
        change (LineScheme.pull (LineScheme.invCoord j.2.val Q j.1) ≫
          LineScheme.chart K j.1) ≫ ProjCoordinates.canonical K = _
        rw [Category.assoc,ProjCoordinates.canonical_chart]
  let p := (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e)
  let w := t ≫ E.hom
  have hp : p ≫ ProjectiveMarks.base K = ProjCoordinates.ground K 1 := by
    calc
      _ = E.inv ≫ SmoothFiber.centerMap V := by
        change ((E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e)) ≫
          ProjectiveMarks.base K = E.inv ≫
            ((FiberEquation.center V).subschemeι ≫ (BlowCenter.down (specialList e) ≫
              ProjectiveMarks.base K))
        simp only [Category.assoc]
      _ = E.inv ≫ (E.hom ≫ ProjCoordinates.ground K 1) :=
        congrArg (E.inv ≫ ·) hE.symm
      _ = _ := E.inv_hom_id_assoc _
  have hν : actualOriginalMarkedSexticToPlane K e ≫ ProjectiveMarks.base K =
      ProjCoordinates.ground K 1 := actual_original_marked_sextic_to_plane_ground K e
  have hOld : w ≫ p =
      t ≫ (FiberEquation.center V).subschemeι ≫ BlowCenter.down (specialList e) := by
    change (t ≫ E.hom) ≫ ((E.inv ≫ (FiberEquation.center V).subschemeι) ≫
      BlowCenter.down (specialList e)) = _
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
  have hReal' : t ≫ (FiberEquation.center V).subschemeι ≫ BlowCenter.down (specialList e) =
      LineScheme.pull (ParameterOpen.project (LineScheme.algebra Q j)) ≫ ProjectiveMarks.front K :=
    hReal
  have hNew : w ≫ actualOriginalMarkedSexticToPlane K e =
      LineScheme.pull (ParameterOpen.project (LineScheme.algebra Q j)) ≫ ProjectiveMarks.front K := by
    let f : CommonOpen.Sheet (LineScheme.algebra Q j) ⟶
        Spec (CommRingCat.of (Polynomial K)) :=
      LineScheme.pull (LineScheme.invCoord j.2.val Q j.1)
    let g : Spec (CommRingCat.of (Polynomial K)) ⟶ ProjCoordinates.space K 1 :=
      ProjCoordinates.standard K j.1
    let ν : ProjCoordinates.space K 1 ⟶ ProjectiveMarks.Plane K :=
      actualOriginalMarkedSexticToPlane K e
    have hOn' : t ≫ E.hom = f ≫ g := hOn
    have hAssoc : (f ≫ g) ≫ ν = f ≫ (g ≫ ν) := Category.assoc f g ν
    have hFront' : f ≫ (g ≫ ν) =
        LineScheme.pull (ParameterOpen.project (LineScheme.algebra Q j)) ≫ ProjectiveMarks.front K :=
      actual_original_marked_front_parameter_composite K j.2.val Q j.1 hFront
    exact (congrArg (fun a : CommonOpen.Sheet (LineScheme.algebra Q j) ⟶
      ProjCoordinates.space K 1 => a ≫ ν) hOn').trans (hAssoc.trans hFront')
  have hw : w ≫ p = w ≫ actualOriginalMarkedSexticToPlane K e :=
    (hOld.trans hReal').trans hNew.symm
  have : IsIntegral (LineScheme.line K) := LineScheme.integral K
  have : IsIntegral (ProjCoordinates.space K 1) :=
    IsIntegral.of_isIso (ProjCoordinates.canonical K)
  have : IsProper (ProjectiveMarks.base K) := ProjectiveMarks.plane_proper K
  have : Nonempty (CommonOpen.Sheet (LineScheme.algebra Q j)).carrier := hNonempty
  have : IsOpenImmersion t := hOpen
  have : IsOpenImmersion w := inferInstanceAs (IsOpenImmersion (t ≫ E.hom))
  have : IsDominant w := by infer_instance
  exact ⟨E,hE,ext_of_isDominant_of_isSeparated (ProjectiveMarks.base K) (hp.trans hν.symm) w hw⟩

end
end EPI.Incidence.Coble.FirstNormalNativeLine
