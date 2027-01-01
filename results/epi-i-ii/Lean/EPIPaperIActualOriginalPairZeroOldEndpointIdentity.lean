import EPIPaperIActualOriginalPairZeroRadialWindow
import EPIPaperISeamLabelling
import EPIPaperIRulingMaps

/-! Same physical original zero-node endpoints on the chosen native
normalization. Prove the labels by equality on the blowup after
inverting the actual radial ratio, not by projection to the node. -/
namespace EPI.Incidence.Coble.FirstNormalNativeConductor
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble EPI.Incidence.Coble.ProjectiveMarks
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.FirstNormalNativeLine
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.LocalDisk
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] (e : FieldOfDefinition →+* K)
private abbrev a₀ := actualOriginalPairZeroEndpointAxis
private abbrev S (b : Bool) := OriginalFrontConductorOverlap K e (a₀ b)
private abbrev ep (b : Bool) := actualOriginalPairZeroEndpointEval K e b
private abbrev φ (b : Bool) := originalFrontConductorOverlapPlaneMap K e (a₀ b)
private abbrev G := markedBinaryGrade K

/-- The exact point of the original binary normalization from the
same overlap evaluation, used in the actual pair-zero readback. -/
def actualOriginalPairZeroBinaryEndpoint (b : Bool) :
    SpecOf K ⟶ space K 1 :=
  Spec.map (CommRingCat.ofHom (ep K e b)) ≫
    Proj.awayι (G K) (originalFrontConductorOverlapDen K e (a₀ b))
      (SetLike.mul_mem_graded (markedSexticForm_grade K e 0) (ProjCoordinates.lin K (a₀ b)))
      (by decide : 0 < (6+1 : ℕ))

variable [CharZero K] [IsAlgClosed K]
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {V : LocalDisk.Cover Y s}

/-- The same selected normalization identifies both labels with the
actual old intersection sections already chosen by OldNodes.slow. -/
theorem actual_original_pair_zero_binary_endpoint_same_old_mark
    (E : (FiberEquation.center V).subscheme ≅ space K 1)
    (hν : (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
      actualOriginalMarkedSexticToPlane K e)
    (d : Separated (specialList e)) (b : Bool) :
    actualOriginalPairZeroBinaryEndpoint K e b ≫ E.inv = OldNodes.slow V d b := by
  let U := SlowContacts.endVector (point e) b
  have hU : U 0 ≠ 0 := by
    cases b
    · norm_num [U,SlowContacts.endVector]
    · exact (opens e).top
  let w : Fin 2 → K := ![0,U 1 / U 0]
  have hw : FastContacts.Represents U 0 w := by
    refine ⟨rfl,U 0,hU,?_⟩
    funext k
    fin_cases k
    · simp [PlaneBlowup.ray]
    · change U 1 = U 0 * (U 1 / U 0)
      exact (mul_div_cancel₀ _ hU).symm
  let L := chooseAll d 0
  let A := ActualOriginalPairZeroRadialWindow K e b L
  let α : S K e b →+* A := algebraMap _ _
  obtain ⟨σ,ε,hε,hρ,hσ⟩ := actual_original_pair_zero_radial_window_lift K e b L
  let f : SpecOf (S K e b) ⟶ space K 1 :=
    Proj.awayι (G K) (originalFrontConductorOverlapDen K e (a₀ b))
      (SetLike.mul_mem_graded (markedSexticForm_grade K e 0) (ProjCoordinates.lin K (a₀ b)))
      (by decide : 0 < (6+1 : ℕ))
  let ν := actualOriginalMarkedSexticToPlane K e
  have hf' : Spec.map (CommRingCat.ofHom (originalFrontConductorOverlapFromForm K e (a₀ b)).toRingHom) ≫
      markedSexticSourceChart K e 0 = f :=
    Proj.SpecMap_awayMap_awayι (G K) (markedSexticForm_grade K e 0)
      (by decide : 0 < 6) (ProjCoordinates.lin K (a₀ b)) rfl
  have hf : f ≫ ν = Spec.map (CommRingCat.ofHom (φ K e b).toRingHom) ≫ front K := by
    rw [← hf']
    exact (actual_original_first_front_overlap_scheme_arrows K e (a₀ b)).2
  let amap := Spec.map (CommRingCat.ofHom α)
  let smap := Spec.map (CommRingCat.ofHom σ)
  let p := Spec.map (CommRingCat.ofHom ε)
  let x := amap ≫ f
  let j := E.inv ≫ (FiberEquation.center V).subschemeι
  let g := x ≫ j
  let z := smap ≫ entry d L 0
  let C := centre (specialList e)
  have hg : g ≫ down (specialList e) =
      amap ≫ Spec.map (CommRingCat.ofHom (φ K e b).toRingHom) ≫ front K := by
    change (x ≫ j) ≫ down (specialList e) = _
    rw [Category.assoc,show j ≫ down (specialList e) = ν from hν]
    change (amap ≫ f) ≫ ν = _
    rw [Category.assoc,hf]
  have hPlaneComp : smap ≫ within L 0 ≫
      Spec.map (CommRingCat.ofHom (radial (specialList e 0) 0)) =
      amap ≫ Spec.map (CommRingCat.ofHom (φ K e b).toRingHom) := by
    change Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (CommRingCat.ofHom (restrictRing L 0)) ≫
      Spec.map (CommRingCat.ofHom (radial (specialList e 0) 0)) = _
    calc
      _ = Spec.map (CommRingCat.ofHom ((σ.comp (restrictRing L 0)).comp
          (radial (specialList e 0) 0))) := by
        rw [← Category.assoc,RulingPoint.compose,RulingPoint.compose]
      _ = Spec.map (CommRingCat.ofHom (α.comp (φ K e b).toRingHom)) :=
        congrArg (fun ρ : Polys K →+* A => Spec.map (CommRingCat.ofHom ρ)) hρ
      _ = _ := (RulingPoint.compose (φ K e b).toRingHom α).symm
  have hz : z ≫ down (specialList e) =
      amap ≫ Spec.map (CommRingCat.ofHom (φ K e b).toRingHom) ≫ front K := by
    change (smap ≫ entry d L 0) ≫ down (specialList e) = _
    rw [Category.assoc,entry_down,← Category.assoc (within L 0),
      ← Category.assoc smap,hPlaneComp,Category.assoc]
  have hCartSquare : ((C.comap ν)*(C.comap ν)).IsEffectiveCartier := by
    rw [← pow_two]
    change (((centre (specialList e)).comap (actualOriginalMarkedSexticToPlane K e))^2).IsEffectiveCartier
    rw [actual_original_first_global_conductor_square_ideal K e]
    exact actual_original_first_conductor_square_cartier K e
  have hCart : (C.comap ν).IsEffectiveCartier := hCartSquare.of_mul_left
  let _ : IsOpenImmersion f := by dsimp only [f]; infer_instance
  let _ : IsOpenImmersion amap := by dsimp only [amap,α,A,ActualOriginalPairZeroRadialWindow]; infer_instance
  let _ : Flat x := by dsimp only [x]; infer_instance
  have hgc : C.comap (g ≫ down (specialList e)) = (C.comap ν).comap x := by
    change C.comap ((x ≫ j) ≫ down (specialList e)) = _
    rw [Category.assoc,show j ≫ down (specialList e) = ν from hν,comap_comp]
  have hgz : g = z := C.blowup_hom_ext (hg.trans hz.symm) (hgc.symm ▸ hCart.comap x)
  have hpa : p ≫ amap = Spec.map (CommRingCat.ofHom (ep K e b)) := by
    change Spec.map (CommRingCat.ofHom ε) ≫ Spec.map (CommRingCat.ofHom α) = _
    exact (RulingPoint.compose α ε).trans
      (congrArg (fun t : S K e b →+* K => Spec.map (CommRingCat.ofHom t)) hε)
  have hDef : actualOriginalPairZeroBinaryEndpoint K e b =
      Spec.map (CommRingCat.ofHom (ep K e b)) ≫ f := rfl
  have hLeft : p ≫ g = (actualOriginalPairZeroBinaryEndpoint K e b ≫ E.inv) ≫
      (FiberEquation.center V).subschemeι := by
    change p ≫ ((amap ≫ f) ≫ (E.inv ≫ (FiberEquation.center V).subschemeι)) = _
    calc
      _ = (p ≫ amap) ≫ f ≫ E.inv ≫ (FiberEquation.center V).subschemeι := by
        simp only [Category.assoc]
      _ = _ := by rw [hpa,hDef]; simp only [Category.assoc]
  let y := p ≫ smap
  have hy : y ≫ within L 0 = atMark w := by
    change (Spec.map (CommRingCat.ofHom ε) ≫ Spec.map (CommRingCat.ofHom σ)) ≫
      Spec.map (CommRingCat.ofHom (restrictRing L 0)) = _
    calc
      _ = Spec.map (CommRingCat.ofHom (ε.comp (σ.comp (restrictRing L 0)))) := by
        rw [Category.assoc,RulingPoint.compose,RulingPoint.compose]
      _ = _ := congrArg (fun t : Polys K →+* K => Spec.map (CommRingCat.ofHom t)) hσ
  obtain ⟨y₀,hy₀,hy₁⟩ := OldNodes.on_ray d 0 0 (show w 0 = 0 from rfl)
  have heq : y = y₀ := (cancel_mono (within L 0)).mp (hy.trans hy₀.symm)
  have hTan : OldNodes.tangentPoint (SlowContacts.separated (opens e)) b =
      MarkLine.rationalAt 0 (w 1) := OldNodes.tangent_chart (SlowContacts.separated (opens e)) hw
  apply (cancel_mono (FiberEquation.center V).subschemeι).mp
  calc
    _ = p ≫ g := hLeft.symm
    _ = p ≫ z := congrArg (fun u : SpecOf A ⟶ central e => p ≫ u) hgz
    _ = y ≫ entry d L 0 := (Category.assoc p smap (entry d L 0)).symm
    _ = y₀ ≫ entry d L 0 := congrArg (fun u => u ≫ entry d L 0) heq
    _ = MarkLine.rationalAt 0 (w 1) ≫ OldNodes.exceptional d 0 := hy₁
    _ = OldNodes.tangentPoint (SlowContacts.separated (opens e)) b ≫ OldNodes.exceptional d 0 :=
      congrArg (fun u => u ≫ OldNodes.exceptional d 0) hTan.symm
    _ = _ := ((OldNodes.first_sections V d).choose_spec.1 b).symm

end
end EPI.Incidence.Coble.FirstNormalNativeConductor
