import BiranIINativeOfficialOrdinaryMarkedExceptionalPrime
import BiranIIOriginalFiniteSecondMarkedSmoothGeometry
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-! Picard generation for the actual original twice marked plane:
every actual line class is the pullback of a plane class times integral
powers of the total proper and near exceptional ideals. The proof
uses the actual open immersion off the marked centre and the precise
prime divisors supplied by the marked exceptional fibre geometry.
This theorem does not assume an abstract roster of codimension-one
points, and does not assert the signs of coefficients of a prime curve. -/
namespace BiranII.OriginalFiniteTwoStagePicardGeneration
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open CategoryTheory.Limits
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.JointOrdinary
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] {ι : Type w} [Fintype ι] {ρ : Type z} [Fintype ρ]
attribute [local instance] MvPolynomial.gradedAlgebra


open TauCeti.AlgebraicGeometry
open BiranII.OriginalFiniteSecondMarkedSmoothGeometry


open BiranII.NativeOfficialOrdinaryMarkedExceptionalPrime
open BiranII.NativeStandardProjectivePlaneIntegral
open EPIPaperI.CriticalOriginalProjectivePlaneProper EPIPaperI.OriginalLabelledPointDisjointness
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped BigOperators

omit [CharZero k] in
private theorem markedStagePicard
    {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    {ν : Type*} [Fintype ν] (m : ν → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (hX : IsIntegral ((⨅ i, (m i).ker : Y.IdealSheafData).blowup)) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let E (i : ν) := (m i).ker.comap β
    ∃ hCart : ∀ i, (E i).IsEffectiveCartier,
      ∀ a : LineBundleClass X,
        ∃ (b : LineBundleClass Y) (v : ν → ℤ),
          a = LineBundleClass.pullback β b * ∏ i, mk (hCart i).toInvertibleSheaf ^ v i := by
  classical
  intro I X β E
  let _ : IsIntegral X := hX
  let _ : IsSeparated π := inferInstance
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
  let _ : IsNoetherian Y := isNoetherian_of_finiteType π
  let _ : IsProper β := I.isProper_blowupToBase_of_isLocallyNoetherian
  let πX := β ≫ π
  let _ : IsProper πX := inferInstanceAs (IsProper (β ≫ π))
  let _ : IsNoetherian X := isNoetherian_of_finiteType πX
  let _ : SmoothOfRelativeDimension 2 πX := smooth_marks π m hbase hDistinct
  let _ : Smooth πX := SmoothOfRelativeDimension.smooth 2 πX
  have hFactY (y : Y) : UniqueFactorizationMonoid (Y.presheaf.stalk y) := by
    let _ := isRegularLocalRing_stalk_of_smooth π y
    infer_instance
  have hFactX (x : X) : UniqueFactorizationMonoid (X.presheaf.stalk x) := by
    let _ := isRegularLocalRing_stalk_of_smooth πX x
    infer_instance
  let _ : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y) := hFactY
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFactX
  have hEach (i : ν) :
      ∃ (hCart : (E i).IsEffectiveCartier) (η : CodimensionOnePoint X),
        E i = vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X) ∧
          (∀ ξ : CodimensionOnePoint X, (ξ : X) ∈ (E i).support ↔ ξ = η) := by
    obtain ⟨_A,_alg,_v,_ρ,_hOpen,_hρ,_eQ,_eS,_hComp,_he,_e,_H,hCart,_hInt,η,hIdeal,hSupport⟩ :=
      actual_native_official_ordinary_marked_exceptional_prime π m hbase hDistinct i
    exact ⟨hCart,η,hIdeal,hSupport⟩
  choose hCart η hIdeal hSupport using hEach
  have hPrime (i : ν) : primeDivisorClass (η i) = (mk (hCart i).toInvertibleSheaf)⁻¹ := by
    rw [primeDivisorClass_def]
    exact congrArg Inv.inv (mk_toInvertibleSheaf_congr _ (hCart i) (hIdeal i).symm)
  let K (i : ν) : Y.IdealSheafData := (m i).ker
  have hK (i : ν) : ((K i).support : Set Y) = Set.range (m i) := by
    let _ : IsClosedImmersion (m i) :=
      isClosedImmersion_of_comp_eq_id π (m i) (hbase i)
    exact ((m i).support_ker).trans (m i).isClosedEmbedding.isClosed_range.closure_eq
  have hSuppY (y : Y) : y ∈ (I.support : Set Y) ↔ ∃ i, y ∈ ((K i).support : Set Y) := by
    change y ∈ ((⨅ i, (m i).ker : Y.IdealSheafData).support : Set Y) ↔ _
    rw [marked_support π m hbase hDistinct]
    simp only [Set.mem_iUnion,hK]
  let V : X.Opens := (I.comap β).support.compl
  let f : V.toScheme ⟶ Y := V.ι ≫ β
  let _ : IsOpenImmersion f := I.isOpenImmersion_compl_support_ι_comp_blowupToBase
  have hOutside (ξ : CodimensionOnePoint X) :
      (ξ : X) ∉ Set.range V.ι ↔ ∃ i : ν, ξ = η i := by
    rw [V.range_ι]
    change ¬ ((ξ : X) ∉ (I.comap β).support) ↔ _
    rw [not_not]
    constructor
    · intro hξ
      rw [support_comap] at hξ
      have hy : β ξ ∈ (I.support : Set Y) := hξ
      obtain ⟨i,hi⟩ := (hSuppY (β ξ)).mp hy
      have hx : (ξ : X) ∈ (E i).support := by
        change (ξ : X) ∈ ((K i).comap β).support
        rw [support_comap]
        exact hi
      exact ⟨i,(hSupport i ξ).mp hx⟩
    · rintro ⟨i,h⟩
      have hx : (ξ : X) ∈ (E i).support := (hSupport i ξ).mpr h
      change (ξ : X) ∈ ((K i).comap β).support at hx
      rw [support_comap] at hx
      have hy : β ξ ∈ ((K i).support : Set Y) := hx
      rw [support_comap]
      exact (hSuppY (β ξ)).mpr ⟨i,hy⟩
  have hSet :
      {primeDivisorClass ξ | (ξ : CodimensionOnePoint X) (_ : (ξ : X) ∉ Set.range V.ι)} =
        Set.range (fun i => primeDivisorClass (η i)) := by
    ext c
    constructor
    · rintro ⟨ξ,hξ,rfl⟩
      obtain ⟨i,rfl⟩ := (hOutside ξ).mp hξ
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨η i,(hOutside (η i)).mpr ⟨i,rfl⟩,rfl⟩
  refine ⟨hCart,?_⟩
  intro a
  obtain ⟨b,hb⟩ := pullback_surjective_of_isOpenImmersion f (LineBundleClass.pullback V.ι a)
  let c := a * (LineBundleClass.pullback β b)⁻¹
  have hc : LineBundleClass.pullback V.ι c = 1 := by
    change LineBundleClass.pullback V.ι (a * (LineBundleClass.pullback β b)⁻¹) = 1
    rw [LineBundleClass.pullback_mul,LineBundleClass.pullback_inv,LineBundleClass.pullback_comp]
    change LineBundleClass.pullback V.ι a * (LineBundleClass.pullback f b)⁻¹ = 1
    rw [hb,mul_inv_cancel]
  have hc' := (pullback_eq_one_iff_mem_closure_of_isOpenImmersion V.ι).mp hc
  rw [hSet,Subgroup.mem_closure_range_iff_of_fintype] at hc'
  obtain ⟨v,hv⟩ := hc'
  have hC : c = ∏ i, mk (hCart i).toInvertibleSheaf ^ (-v i) := by
    rw [hv]
    apply Finset.prod_congr rfl
    intro i _
    rw [hPrime i,inv_zpow,zpow_neg]
  refine ⟨b,fun i => -v i,?_⟩
  calc
    a = LineBundleClass.pullback β b * c := by simp [c,mul_left_comm]
    _ = _ := by rw [hC]

/- Two successive actual finite-mark blowups introduce just their
exceptional generators, with the first generators pulled back to
the actual second surface. All integers are allowed. -/
omit [CharZero k] in
private theorem both_stages {P : Scheme.{u}} [IsIntegral P]
    (π₀ : P ⟶ Spec (.of k)) [IsProper π₀] [SmoothOfRelativeDimension 2 π₀]
    (m₁ : ι → (Spec (.of k) ⟶ P)) (hbase₁ : ∀ j, m₁ j ≫ π₀ = 𝟙 _)
    (hDistinct₁ : Function.Injective (fun j => m₁ j (⊥ : PrimeSpectrum k)))
    (I₁ : P.IdealSheafData) (eI : I₁ = ⨅ i, (m₁ i).ker)
    (q : ρ → (Spec (.of k) ⟶ I₁.blowup))
    (π : I₁.blowup ⟶ Spec (.of k))
    [IsProper π] [SmoothOfRelativeDimension 2 π]
    (hq : ∀ j, q j ≫ π = 𝟙 _)
    (hDistinct : Function.Injective (fun j => q j (⊥ : PrimeSpectrum k)))
    (hFirst : IsIntegral I₁.blowup)
    (hSecond : IsIntegral (⨅ j, (q j).ker : I₁.blowup.IdealSheafData).blowup) :
    let X₁ := I₁.blowup
    let β₁ := I₁.blowupToBase
    let I₂ : X₁.IdealSheafData := ⨅ i, (q i).ker
    let X₂ := I₂.blowup
    let β₂ := I₂.blowupToBase
    ∃ (hCart₁ : ∀ i, ((m₁ i).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((q r).ker.comap β₂).IsEffectiveCartier),
      ∀ a : LineBundleClass X₂,
        ∃ (b : LineBundleClass P) (nV : ι → ℤ) (nH : ρ → ℤ),
          a = LineBundleClass.pullback (β₂ ≫ β₁) b *
            (∏ i, LineBundleClass.pullback β₂ (mk (hCart₁ i).toInvertibleSheaf) ^ nV i) *
            (∏ r, mk (hCart₂ r).toInvertibleSheaf ^ nH r) := by
  classical
  intro X₁ β₁ I₂ X₂ β₂
  subst I₁
  let _ : IsIntegral X₁ := hFirst
  obtain ⟨hCart₁,hP₁⟩ := markedStagePicard π₀ m₁ hbase₁ hDistinct₁ hFirst
  obtain ⟨hCart₂,hP₂⟩ := markedStagePicard π q hq hDistinct hSecond
  refine ⟨hCart₁,hCart₂,?_⟩
  intro a
  obtain ⟨b,nH,hb⟩ := hP₂ a
  obtain ⟨c,nV,hc⟩ := hP₁ b
  refine ⟨c,nV,nH,?_⟩
  let A₁ (i : ι) : LineBundleClass X₁ := mk (hCart₁ i).toInvertibleSheaf
  let A₂ (r : ρ) : LineBundleClass X₂ := mk (hCart₂ r).toInvertibleSheaf
  have hProd : LineBundleClass.pullback β₂ (∏ i, A₁ i ^ nV i) =
      ∏ i, LineBundleClass.pullback β₂ (A₁ i ^ nV i) :=
    map_prod (LineBundleClass.pullbackHom β₂) (fun i => A₁ i ^ nV i) Finset.univ
  have hb' : a = LineBundleClass.pullback β₂ b * ∏ r, A₂ r ^ nH r := hb
  have hc' : b = LineBundleClass.pullback β₁ c * ∏ i, A₁ i ^ nV i := hc
  change a = LineBundleClass.pullback (β₂ ≫ β₁) c *
    (∏ i, LineBundleClass.pullback β₂ (A₁ i) ^ nV i) *
    (∏ r, A₂ r ^ nH r)
  rw [hb',hc',LineBundleClass.pullback_mul,hProd]
  simp only [LineBundleClass.pullback_comp,LineBundleClass.pullback_zpow]


theorem actual_original_finite_two_stage_picard_generation
    (p : ι → k × k) (hp : Function.Injective p)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ i, q i ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun i => q i (⊥ : PrimeSpectrum k))) :
    let I₁ := originalFiniteProjectiveCenter p
    let X₁ := I₁.blowup
    let β₁ := I₁.blowupToBase
    let I₂ : X₁.IdealSheafData := ⨅ i, (q i).ker
    let X₂ := I₂.blowup
    let β₂ := I₂.blowupToBase
    ∃ (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((q r).ker.comap β₂).IsEffectiveCartier),
      ∀ a : LineBundleClass X₂,
        ∃ (b : LineBundleClass (originalPlane k)) (nV : ι → ℤ) (nH : ρ → ℤ),
          a = LineBundleClass.pullback (β₂ ≫ β₁) b *
            (∏ i, LineBundleClass.pullback β₂ (mk (hCart₁ i).toInvertibleSheaf) ^ nV i) *
            (∏ r, mk (hCart₂ r).toInvertibleSheaf ^ nH r) := by
  let P := originalPlane k
  let X₁ := (originalFiniteProjectiveCenter p).blowup
  let π₀ := Proj.toSpecCoeff (grade k)
  let _ : IsIntegral P := actual_native_coordinate_projective_space_integral (0 : Fin 3)
  let _ : SmoothOfRelativeDimension 2 π₀ := EPI.Incidence.Coble.ProperBridge.smooth_space k 2
  let _ : IsProper π₀ := original_projective_plane_to_coefficient_isProper k
  let m₁ (j : ι) := originalPointX₀ (p j).1 (p j).2
  have hbase₁ (j : ι) : m₁ j ≫ π₀ = 𝟙 (Spec (CommRingCat.of k)) :=
    originalPointX₀_over_coefficients (p j).1 (p j).2
  have hDistinct₁ : Function.Injective (fun j : ι => m₁ j (⊥ : PrimeSpectrum k)) := by
    intro i j h
    exact hp (original_point_eq_forces_coordinates (p i).1 (p i).2 (p j).1 (p j).2
      (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k) h)
  have hFirst := actual_original_finite_first_geometry p hp
  let _ : IsIntegral X₁ := hFirst.1
  let _ : IsProper (originalGlobalFirstGround p) := hFirst.2.1
  let _ : SmoothOfRelativeDimension 2 (originalGlobalFirstGround p) := hFirst.2.2
  have hSecond := actual_original_finite_second_marked_smooth_geometry p hp q hq hDistinct
  exact both_stages (P:=originalPlane k) π₀ m₁ hbase₁ hDistinct₁ (originalFiniteProjectiveCenter p) rfl q (originalGlobalFirstGround p) hq hDistinct hFirst.1 hSecond.1

end
end BiranII.OriginalFiniteTwoStagePicardGeneration
