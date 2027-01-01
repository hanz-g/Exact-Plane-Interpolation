import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import EPIPaperISexticOriginalCobleDVRSecondGlobalOldPunctureNativeCartesian
import EPIPaperISexticOriginalCobleDVRSecondGlobalDegreeOneCover

/-! The genuine central puncture is quasi-compact over the original
global second Rees. Principal opens in the checked degree-one chart
cover have compact preimages by the exact puncture pullback. Compact
opens are covered by finitely many of these; this needs no locality
instance for a morphism property. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev P := originalCobleDVRSecondCentralPunctureToGlobal K v

private theorem isCompact_preimage_chart_basic {X Y : Scheme.{u}}
    {A B : CommRingCat.{u}} (f : X ⟶ Y) (a : Spec A ⟶ Y) (b : Spec B ⟶ X)
    (m : A ⟶ B) (h : IsPullback (Spec.map m) b a f) (r : A) :
    IsCompact (f ⁻¹' (a '' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)))) := by
  let U : (Spec A).Opens := PrimeSpectrum.basicOpen r
  let V : (Spec B).Opens := PrimeSpectrum.basicOpen (m r)
  have hV : Spec.map m ⁻¹ᵁ U = V := SpecMap_preimage_basicOpen m r
  have h₀ : (Spec.map m).base ⁻¹' (U : Set (Spec A)) = (V : Set (Spec B)) :=
    congrArg (fun W : (Spec B).Opens => (W : Set (Spec B))) hV
  have h₁ : b.base '' ((Spec.map m).base ⁻¹' (U : Set (Spec A))) =
      f.base ⁻¹' (a.base '' (U : Set (Spec A))) :=
    Scheme.image_preimage_eq_of_isPullback h (U : Set (Spec A))
  have h₂ : b.base '' (V : Set (Spec B)) = f.base ⁻¹' (a.base '' (U : Set (Spec A))) :=
    (congrArg (fun S : Set (Spec B) => b.base '' S) h₀.symm).trans h₁
  have hV' : IsCompact (V : Set (Spec B)) := PrimeSpectrum.isCompact_basicOpen (m r)
  exact (congrArg (fun S : Set X => IsCompact S) h₂).mp (hV'.image b.continuous)

private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev ChartIndex := Σ U : (F K v).affineOpens, actualReesIndex (J K v U)
private abbrev chartRing (i : ChartIndex K v) := actualReesChart (J K v i.1) i.2
private abbrev chartArrow (i : ChartIndex K v) :=
  originalCobleDVRSecondGlobalDegreeOneArrow K v i.1 i.2
private abbrev BasicIndex := Σ i : ChartIndex K v, chartRing K v i

private def chartBasicImage (w : BasicIndex K v) : Set (Y K v) :=
  chartArrow K v w.1 '' (PrimeSpectrum.basicOpen w.2 : Set (PrimeSpectrum (chartRing K v w.1)))

private theorem chartBasicImage_isOpen (w : BasicIndex K v) : IsOpen (chartBasicImage K v w) := by
  let U := w.1.1
  let t := w.1.2
  let a := chartArrow K v w.1
  let _ : IsOpenImmersion a := @IsOpenImmersion.comp _ _ _
    (ambientNativeChartArrow (J K v U) t) (originalCobleDVRSecondGlobalReesChart K v U)
    (nativeAmbientChart_isOpenImmersion (J K v U) t)
    (originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U)
  exact a.isOpenEmbedding.isOpenMap _ PrimeSpectrum.isOpen_basicOpen

private theorem chartBasicImage_preimage_compact (w : BasicIndex K v) :
    IsCompact (P K v ⁻¹' chartBasicImage K v w) := by
  let i := w.1
  let U := i.1
  let t := i.2
  let B := chartRing K v i
  let C := OriginalCobleDVRSecondGlobalDegreeOneCentralRing K v U t
  let L := Localization.Away (originalCobleDVRSecondGlobalOldPunctureParameter K v U t)
  let m₀ : CommRingCat.of B ⟶ CommRingCat.of C :=
    CommRingCat.ofHom (Ideal.Quotient.mk (originalCobleDVRSecondGlobalDegreeOneTauIdeal K v U t))
  let m₁ : CommRingCat.of C ⟶ CommRingCat.of L := CommRingCat.ofHom (algebraMap C L)
  let s := originalCobleDVRSecondGlobalOldPunctureNativeToGlobalPuncture K v U t
  have h : IsPullback (Spec.map (m₀ ≫ m₁)) s (chartArrow K v i) (P K v) := by
    rw [Spec.map_comp m₀ m₁]
    exact originalCobleDVRSecondGlobalOldPunctureNative_cartesian K v U t
  exact isCompact_preimage_chart_basic (P K v) (chartArrow K v i) s (m₀ ≫ m₁) h w.2

private theorem chartBasicImage_mem_subset (V : Set (Y K v)) (hV : IsOpen V)
    (x : Y K v) (hx : x ∈ V) :
    ∃ w : BasicIndex K v, x ∈ chartBasicImage K v w ∧ chartBasicImage K v w ⊆ V := by
  have hcover : ∃ i : ChartIndex K v, ∃ y : Spec (CommRingCat.of (chartRing K v i)),
      chartArrow K v i y = x :=
    (originalCobleDVRSecondGlobalDegreeOneOpenCover K v).exists_eq x
  obtain ⟨i, y, hy⟩ := hcover
  let a := chartArrow K v i
  let V' := a ⁻¹' V
  have hy' : y ∈ V' := by
    change a y ∈ V
    exact (congrArg (fun z : Y K v => z ∈ V) hy).mpr hx
  obtain ⟨_, ⟨r, rfl⟩, hyr, hrV⟩ :=
    TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
      (PrimeSpectrum.isTopologicalBasis_basic_opens (R := chartRing K v i))
      hy' (a.continuous.isOpen_preimage _ hV)
  refine ⟨⟨i,r⟩, ⟨y,hyr,hy⟩, ?_⟩
  exact Set.image_subset_iff.mpr hrV

theorem originalCobleDVRSecondCentralPuncture_quasiCompact : QuasiCompact (P K v) := by
  classical
  constructor
  intro V hV hcompact
  let A := {w : BasicIndex K v // chartBasicImage K v w ⊆ V}
  let D (w : A) := chartBasicImage K v w.val
  have hcov : V ⊆ ⋃ w : A, D w := by
    intro x hx
    obtain ⟨w, hxw, hw⟩ := chartBasicImage_mem_subset K v V hV x hx
    exact Set.mem_iUnion.mpr ⟨⟨w,hw⟩, hxw⟩
  obtain ⟨T, hT⟩ := hcompact.elim_finite_subcover D
    (fun w => chartBasicImage_isOpen K v w.val) hcov
  have hVeq : V = ⋃ w ∈ T, D w := by
    refine Set.Subset.antisymm hT ?_
    exact Set.iUnion_subset fun w => Set.iUnion_subset fun _ => w.property
  rw [hVeq]
  simp only [Set.preimage_iUnion]
  exact T.isCompact_biUnion (fun w _ => chartBasicImage_preimage_compact K v w.val)

theorem originalCobleDVRSecondOldClosure_ambient_kernel_on_native_chart
    (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :
    (originalCobleDVRSecondOldClosureToCentral K v ≫ originalCobleDVRSecondCentralToGlobal K v).ker.comap
        (originalCobleDVRSecondGlobalDegreeOneArrow K v U t) =
      (originalCobleDVRSecondGlobalOldPunctureLocalizationInclusion K v U t ≫
        originalCobleDVRSecondGlobalDegreeOneCentralNativeInclusion K v U t).ker := by
  let f := P K v
  let a := originalCobleDVRSecondGlobalDegreeOneArrow K v U t
  let s := originalCobleDVRSecondGlobalOldPunctureNativeToGlobalPuncture K v U t
  let q := originalCobleDVRSecondGlobalOldPunctureLocalizationInclusion K v U t ≫
    originalCobleDVRSecondGlobalDegreeOneCentralNativeInclusion K v U t
  let g := originalCobleDVRSecondOldClosureToCentral K v ≫ originalCobleDVRSecondCentralToGlobal K v
  let _ : QuasiCompact f := originalCobleDVRSecondCentralPuncture_quasiCompact K v
  let _ : IsOpenImmersion a := @IsOpenImmersion.comp _ _ _
    (ambientNativeChartArrow (J K v U) t) (originalCobleDVRSecondGlobalReesChart K v U)
    (nativeAmbientChart_isOpenImmersion (J K v U) t)
    (originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U)
  have hPB : IsPullback q s a f := originalCobleDVRSecondGlobalOldPunctureNative_cartesian K v U t
  have h₀ : g.ker.comap a = f.ker.comap a :=
    congrArg (fun D => D.comap a) (originalCobleDVRSecondOldClosure_ambient_kernel K v)
  have h₁ : f.ker.comap a = q.ker := by
    ext L : 2
    exact (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion f.ker a L).trans
      (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f q s a hPB L).symm
  exact h₀.trans h₁

end EPIPaperISexticProj.E0AlgebraicSpecialization
