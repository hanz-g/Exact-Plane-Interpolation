import BiranIIOriginalFirstSelectedFormalTotalWeightedSquare
import BiranIIOriginalFirstPrebaseExceptionalFibre
import BiranIIOriginalFirstPrebaseExceptionalLabelKernel
import BiranIIOriginalFirstPrebaseExceptionalWeightedTrace
import BiranIINativeRationalPointFrameChoice
import EPIActualNativePullbackTensorCofinalIso
import BiranIINativeFormalZeroClosedLift
import EPIActualPullbackOpenFrame

/-! The same original first exceptional projective plane retains its
literal weighted line restriction under the already chosen formal
branch. The exceptional arrow on T is the actual Cartesian pullback
of that original E_i, not an independent point or projective plane. -/
namespace BiranII.OriginalFirstSelectedFormalExceptionalTrace
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPrebaseExceptionalLabelKernel
open BiranII.OriginalFirstPrebaseExceptionalWeightedTrace BiranII.NativeRationalPointFrameChoice
open BiranII.OriginalFirstSelectedFormalTotalWeightedSquare BiranII.OriginalSurfaceAffineLabel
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
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "oldMark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


local notation "z₀" => (parameterZero (k := k))
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface
  (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "emb" i:arg => (pullback.fst uY (p i) ≫ pullback.fst Pu z₀)
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))
attribute [local instance] MvPolynomial.gradedAlgebra

def Comparison (k : Type u) [Field k] {T Z B : Scheme.{u}}
    (pZ : T ⟶ Z) (rT : T ⟶ Spec (CommRingCat.of (PowerSeries k)))
    (j : B ⟶ Z) (r : B ⟶ Spec (CommRingCat.of k))
    (K : T.IdealSheafData) (Q : T.Modules) (n : ℕ) : Prop :=
  ∃ (jF : B ⟶ T) (e : B ≅ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)),
    jF ≫ pZ = j ∧
    jF ≫ rT = r ≫ Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k)) ∧
    IsPullback (𝟙 B) jF j pZ ∧ IsClosedImmersion jF ∧ jF.ker = K ∧
    e.hom ≫ Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) = r ∧
    Nonempty ((Scheme.Modules.pullback jF).obj Q ≅
      (Scheme.Modules.pullback e.hom).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (n : ℤ)))

theorem actual_original_first_selected_formal_exceptional_trace
    (t : R) (E : (Spec (CommRingCat.of R)).Opens)
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    (hl : (l ≫ E.ι) ≫ mu t = tau)
    (sV : Finset ι) (nV : ι → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (i : ι) (hi : i ∈ sV)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEt : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))) :
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let _X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let T := pullback pE l
    let rT := pullback.snd pE l
    let pZ : T ⟶ Zb := (pullback.fst pE l ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
    let toY : T ⟶ Y := pZ ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    let JV : (Zb).IdealSheafData := ∏ a ∈ sV, (((oldMark a).ker).comap proj) ^ nV a
    let Q := siteTensor ((Scheme.Modules.pullback toY).obj D₀) ((Scheme.Modules.pullback pZ).obj JV.sheaf)
    let K := (((oldMark i).ker).comap proj).comap pZ
    Comparison k pZ rT (emb i) (pullback.snd uY (p i)) K Q (nV i) := by
  classical
  intro X₀ pX X' pE T rT pZ toY JV Q K
  obtain ⟨_ρ,_uT,_hρY,_hρS,_Hρ,_huY,_huS,_Hleft,H,_hpFlat,_hρFlat,_hρAff,_hDR,_hJ,_eQ⟩ :=
    actual_original_first_selected_formal_total_weighted_square
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) t E l hl sV nV D₀ hD₀
  let B := pullback uY (p i)
  let j : B ⟶ Zb := emb i
  let r : B ⟶ Spec (CommRingCat.of k) := pullback.snd uY (p i)
  have Hmark : IsPullback j r proj (oldMark i) :=
    actual_original_first_prebase_exceptional_fibre_cartesian
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i
  have hmS : oldMark i ≫ pullback.fst π (originalParameterProjection k) = p i := by
    unfold originalSurfaceZeroRosterMark
    exact pullback.lift_fst _ _ _
  have hmτ : oldMark i ≫ pullback.snd π (originalParameterProjection k) = z₀ := by
    unfold originalSurfaceZeroRosterMark
    exact pullback.lift_snd _ _ _
  have hjτ : j ≫ Pu = r ≫ z₀ := by
    change j ≫ (proj ≫ pullback.snd π (originalParameterProjection k)) = _
    rw [← Category.assoc,Hmark.w,Category.assoc,hmτ]
  let bY := pullback.fst π (originalParameterProjection k) ≫ π
  have hmG : oldMark i ≫ bY = 𝟙 (Spec (CommRingCat.of k)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π) hmS).trans (hbase i))
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : IsClosedImmersion (oldMark i) :=
    isClosedImmersion_of_comp_eq_id bY (oldMark i) hmG
  let _ : IsClosedImmersion j := MorphismProperty.of_isPullback (P := @IsClosedImmersion) Hmark.flip inferInstance
  obtain ⟨jF,hF₁,hF₂,HF,hClosed,hK₀⟩ :=
    BiranII.NativeFormalZeroClosedLift.actual_native_formal_zero_closed_lift k Pu pZ rT H j r hjτ
  let _ : IsClosedImmersion jF := hClosed
  have hKj : j.ker = (oldMark i).ker.comap proj :=
    actual_original_first_prebase_exceptional_label_kernel
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i
  have hK : jF.ker = K := hK₀.trans (congrArg (fun L : (Zb).IdealSheafData => L.comap pZ) hKj)
  obtain ⟨_b,_hb,e,_he,hg,_hE,hTrace⟩ :=
    actual_original_first_prebase_exceptional_D0_weighted_vertical_trace
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) D₀ sV nV i hi coord hKer hEt
  dsimp only at hTrace
  obtain ⟨⟨eA₀⟩,⟨eA₁⟩,_⟩ := hTrace
  refine ⟨jF,e,hF₁,hF₂,HF,inferInstance,hK,hg,?_⟩
  let ToY := proj ≫ pullback.fst π (originalParameterProjection k)
  let DT := (Scheme.Modules.pullback toY).obj D₀
  let JT := (Scheme.Modules.pullback pZ).obj JV.sheaf
  have hD := pullback_hasNativeCofinalFrames toY D₀ hD₀
  have hAtlas : RegularPrincipalAroundEveryPoint JV :=
    actual_original_first_weighted_vertical_global_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) sV nV
  have hJ := pullback_hasNativeCofinalFrames pZ JV.sheaf (ideal_hasNativeCofinalFrames JV hAtlas)
  obtain ⟨eT⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames jF DT JT hD hJ
  obtain ⟨U,p₀,hp₀,⟨e₀⟩⟩ := actual_native_rational_point_frame_choice (p i) D₀ hD₀
  let ePt : (Scheme.Modules.pullback (p i)).obj D₀ ≅ SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf :=
    (Scheme.Modules.pullbackCongr hp₀.symm).app D₀ ≪≫
      ((Scheme.Modules.pullbackComp p₀ U.ι).app D₀).symm ≪≫
      (Scheme.Modules.pullback p₀).mapIso e₀ ≪≫
      EPI.ActualPullbackOpenFrame.pullbackUnitIso p₀
  let eR₀ := (Scheme.Modules.pullback r).mapIso ePt ≪≫ EPI.ActualPullbackOpenFrame.pullbackUnitIso r
  have hToY : jF ≫ toY = j ≫ ToY :=
    (Category.assoc jF pZ ToY).symm.trans (congrArg (· ≫ ToY) hF₁)
  let eD : (Scheme.Modules.pullback jF).obj DT ≅ SheafOfModules.unit B.ringCatSheaf :=
    (Scheme.Modules.pullbackComp jF toY).app D₀ ≪≫
      (Scheme.Modules.pullbackCongr hToY).app D₀ ≪≫ eA₀ ≪≫ eR₀
  let TW := (Scheme.Modules.pullback e.hom).obj
    (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (nV i : ℤ))
  let eJ : (Scheme.Modules.pullback jF).obj JT ≅ TW :=
    (Scheme.Modules.pullbackComp jF pZ).app JV.sheaf ≪≫
      (Scheme.Modules.pullbackCongr hF₁).app JV.sheaf ≪≫ eA₁
  exact ⟨eT ≪≫ TauCeti.SheafOfModules.tensorProductCongrLeft B.sheaf
      (N := (Scheme.Modules.pullback jF).obj JT) eD ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight B.sheaf
      (M := SheafOfModules.unit B.ringCatSheaf) eJ ≪≫
    TauCeti.SheafOfModules.tensorProductUnitIsoLeft B.sheaf TW⟩

end
end BiranII.OriginalFirstSelectedFormalExceptionalTrace
