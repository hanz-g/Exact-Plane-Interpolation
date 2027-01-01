import BiranIIOriginalFirstSelectedFormalGenericIso
import BiranIIOriginalFirstWeightedVerticalGlobalAtlas
import BiranIINativeTotalWeightedLineRetainVertical
import BiranIIRegularPrincipalIdealOpenCover
import EPIActualNativeRegularIdealPullbackAtlases

/-! The genuine first total on the same original formal branch l, over
Y_R=Y×Spec k[[τ]]. Read both Cartesian squares and exact arrows pZ,uT,ρ.
The retained vertical weighted ideal of Q is the pullback of the actual
original absolute zero-label product after scalar pullback, not an
independently chosen ideal. Gives the real Q line input for local
first codimension-three Rees cohomology, without asserting it. -/
namespace BiranII.OriginalFirstSelectedFormalTotalWeightedSquare
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalSelectedFormalBranchFlat BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open BiranII.RegularPrincipalIdealOpenCover
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open EPI.ActualSiteTensorSection BiranII.NativeCofinalSiteTensorFrame
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
variable {R : Type u} [CommRing R] [Algebra k R]
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)
local notation "tau" => (Spec.map (CommRingCat.ofHom qe))
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k (PowerSeries k))))
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "oldMark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)

theorem actual_original_first_selected_formal_total_weighted_square
    (t : R) (E : (Spec (CommRingCat.of R)).Opens)
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    (hl : (l ≫ E.ι) ≫ mu t = tau)
    (sV : Finset ι) (nV : ι → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let _X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let T := pullback pE l
    let rT := pullback.snd pE l
    let pZ : T ⟶ Zb := (pullback.fst pE l ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
    let toY : T ⟶ Y := pZ ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    let YR := pullback π gk
    let J₀ : (pullback π (originalParameterProjection k)).IdealSheafData :=
      ∏ i ∈ sV, ((oldMark i).ker) ^ nV i
    let JV : (Zb).IdealSheafData := ∏ i ∈ sV, (((oldMark i).ker).comap proj) ^ nV i
    let DR := (Scheme.Modules.pullback (pullback.fst π gk)).obj D₀
    let Q := siteTensor ((Scheme.Modules.pullback toY).obj D₀) ((Scheme.Modules.pullback pZ).obj JV.sheaf)
    ∃ (ρ : YR ⟶ pullback π (originalParameterProjection k)) (uT : T ⟶ YR),
      ρ ≫ pullback.fst π (originalParameterProjection k) = pullback.fst π gk ∧
      ρ ≫ pullback.snd π (originalParameterProjection k) = pullback.snd π gk ≫ tau ∧
      IsPullback ρ (pullback.snd π gk) (pullback.snd π (originalParameterProjection k)) tau ∧
      uT ≫ pullback.fst π gk = toY ∧ uT ≫ pullback.snd π gk = rT ∧
      IsPullback pZ uT proj ρ ∧ IsPullback pZ rT Pu tau ∧
      Flat pZ ∧ Flat ρ ∧ IsAffineHom ρ ∧
      HasNativeCofinalFrames DR ∧
      JV.comap pZ = (J₀.comap ρ).comap uT ∧
      Nonempty (Q ≅ siteTensor ((Scheme.Modules.pullback uT).obj DR) ((J₀.comap ρ).comap uT).sheaf) := by
  classical
  intro X₀ pX X' pE T rT pZ toY YR J₀ JV DR Q
  have hτ : tau ≫ originalParameterProjection k = gk := by
    unfold originalParameterProjection
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change Polynomial.eval₂ (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X (Polynomial.C c) =
      algebraMap k (PowerSeries k) c
    rw [Polynomial.eval₂_C,PowerSeries.C_eq_algebraMap]
  have H₁ : IsPullback (pullback.fst pE l) rT pE l := IsPullback.of_hasPullback pE l
  have H₂ : IsPullback (pullback.fst pX E.ι) pE pX E.ι := IsPullback.of_hasPullback pX E.ι
  have H₃ : IsPullback (pullback.fst Pu (mu t)) pX Pu (mu t) := IsPullback.of_hasPullback Pu (mu t)
  have H : IsPullback pZ rT Pu ((l ≫ E.ι) ≫ mu t) :=
    (H₁.paste_horiz H₂).paste_horiz H₃
  rw [hl] at H
  let ρ : YR ⟶ pullback π (originalParameterProjection k) :=
    pullback.lift (pullback.fst π gk) (pullback.snd π gk ≫ tau) (by
      rw [Category.assoc,hτ,pullback.condition])
  have hρY : ρ ≫ pullback.fst π (originalParameterProjection k) = pullback.fst π gk :=
    pullback.lift_fst _ _ _
  have hρS : ρ ≫ pullback.snd π (originalParameterProjection k) = pullback.snd π gk ≫ tau :=
    pullback.lift_snd _ _ _
  have HρOuter : IsPullback (ρ ≫ pullback.fst π (originalParameterProjection k))
      (pullback.snd π gk) π (tau ≫ originalParameterProjection k) := by
    rw [hρY,hτ]
    exact IsPullback.of_hasPullback π gk
  have Hρ : IsPullback ρ (pullback.snd π gk) (pullback.snd π (originalParameterProjection k)) tau :=
    HρOuter.of_right hρS (IsPullback.of_hasPullback π (originalParameterProjection k))
  have hbaseT : toY ≫ π = rT ≫ gk := by
    calc
      _ = pZ ≫ proj ≫ (pullback.fst π (originalParameterProjection k) ≫ π) := by
        simp only [toY,Category.assoc]
      _ = pZ ≫ proj ≫ (pullback.snd π (originalParameterProjection k) ≫ originalParameterProjection k) := by
        rw [pullback.condition]
      _ = (pZ ≫ Pu) ≫ originalParameterProjection k := by
        change _ = (pZ ≫ (proj ≫ pullback.snd π (originalParameterProjection k))) ≫ originalParameterProjection k
        simp only [Category.assoc]
      _ = (rT ≫ tau) ≫ originalParameterProjection k := congrArg (· ≫ originalParameterProjection k) H.w
      _ = _ := by rw [Category.assoc,hτ]
  let uT : T ⟶ YR := pullback.lift toY rT hbaseT
  have huY : uT ≫ pullback.fst π gk = toY := pullback.lift_fst _ _ _
  have huS : uT ≫ pullback.snd π gk = rT := pullback.lift_snd _ _ _
  have hw : pZ ≫ proj = uT ≫ ρ := by
    apply pullback.hom_ext
    · calc
        (pZ ≫ proj) ≫ pullback.fst π (originalParameterProjection k) = toY :=
          Category.assoc _ _ _
        _ = uT ≫ pullback.fst π gk := huY.symm
        _ = uT ≫ (ρ ≫ pullback.fst π (originalParameterProjection k)) :=
          congrArg (uT ≫ ·) hρY.symm
        _ = (uT ≫ ρ) ≫ pullback.fst π (originalParameterProjection k) := (Category.assoc _ _ _).symm
    · calc
        (pZ ≫ proj) ≫ pullback.snd π (originalParameterProjection k) = pZ ≫ Pu :=
          Category.assoc _ _ _
        _ = rT ≫ tau := H.w
        _ = (uT ≫ pullback.snd π gk) ≫ tau := congrArg (· ≫ tau) huS.symm
        _ = uT ≫ (pullback.snd π gk ≫ tau) := Category.assoc _ _ _
        _ = uT ≫ (ρ ≫ pullback.snd π (originalParameterProjection k)) := congrArg (uT ≫ ·) hρS.symm
        _ = (uT ≫ ρ) ≫ pullback.snd π (originalParameterProjection k) := (Category.assoc _ _ _).symm
  have HP : IsPullback pZ (uT ≫ pullback.snd π gk)
      (proj ≫ pullback.snd π (originalParameterProjection k)) tau := by
    rw [huS]
    exact H
  have Hleft : IsPullback pZ uT proj ρ := HP.of_bot hw Hρ
  have hfτ : Flat tau := Flat.SpecMap_iff.mpr (actual_polynomial_to_formal_parameter_flat k)
  have hpFlat : Flat pZ := MorphismProperty.of_isPullback (P := @Flat) H.flip hfτ
  have hρFlat : Flat ρ := MorphismProperty.of_isPullback (P := @Flat) Hρ.flip hfτ
  have hafτ : IsAffineHom tau := isAffineHom_of_isAffine tau
  have hρAff : IsAffineHom ρ := MorphismProperty.of_isPullback (P := @IsAffineHom) Hρ.flip hafτ
  let _ : Flat pZ := hpFlat
  have hDR : HasNativeCofinalFrames DR := pullback_hasNativeCofinalFrames _ D₀ hD₀
  have hV : RegularPrincipalAroundEveryPoint JV :=
    actual_original_first_weighted_vertical_global_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) sV nV
  have hV' : RegularPrincipalAroundEveryPoint (JV.comap pZ) :=
    regular_principal_ideal_of_flat_pullback pZ JV hV
  have hJV : J₀.comap proj = JV := by
    change (∏ i ∈ sV, ((oldMark i).ker)^nV i).comap proj =
      ∏ i ∈ sV, (((oldMark i).ker).comap proj)^nV i
    rw [Scheme.IdealSheafData.comap_prod]
    simp only [Scheme.IdealSheafData.comap_pow]
  have hJ : JV.comap pZ = (J₀.comap ρ).comap uT := by
    rw [← hJV,← Scheme.IdealSheafData.comap_comp,← Scheme.IdealSheafData.comap_comp,hw]
  obtain ⟨eJ₀,_⟩ := exists_native_pullback_regular_ideal_iso_of_atlases pZ JV (JV.comap pZ) rfl hV hV'
  let V₀ := (Scheme.Modules.pullback pZ).obj JV.sheaf
  let V₁ := ((J₀.comap ρ).comap uT).sheaf
  let eJ : V₀ ≅ V₁ := eJ₀ ≪≫ eqToIso (congrArg (fun D : T.IdealSheafData => D.sheaf) hJ)
  let eD : (Scheme.Modules.pullback toY).obj D₀ ≅ (Scheme.Modules.pullback uT).obj DR :=
    (pullbackCongr huY.symm).app D₀ ≪≫ ((pullbackComp uT (pullback.fst π gk)).app D₀).symm
  let eQ : Q ≅ siteTensor ((Scheme.Modules.pullback uT).obj DR) V₁ :=
    TauCeti.SheafOfModules.tensorProductCongrLeft T.sheaf (N := V₀) eD ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight T.sheaf (M := (Scheme.Modules.pullback uT).obj DR) eJ
  exact ⟨ρ,uT,hρY,hρS,Hρ,huY,huS,Hleft,H,hpFlat,hρFlat,hρAff,hDR,hJ,⟨eQ⟩⟩

end
end BiranII.OriginalFirstSelectedFormalTotalWeightedSquare
