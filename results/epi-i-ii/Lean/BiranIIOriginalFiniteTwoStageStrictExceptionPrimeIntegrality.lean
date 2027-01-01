import BiranIINativeOfficialOrdinaryMarkedExceptionalPrime
import BiranIIOriginalFiniteTwoStageEulerGeometry
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-! Every actual strict first exceptional subscheme on the original
twice marked plane is integral, including first marks with no
incident second mark. This is independent of the strict-versus-total
ideal factorization. The actual first exceptional generic point has
codimension one, while all the actual second rational marks have
codimension two on the same smooth first surface. Its strict transform
is the actual blowup of that integral exceptional curve. -/
namespace BiranII.OriginalFiniteTwoStageStrictExceptionPrimeIntegrality
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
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


open Order
open BiranII.NativeOfficialOrdinaryMarkedExceptionalPrime
open EPIPaperI.CriticalOriginalProjectivePlaneProper EPIPaperI.OriginalLabelledPointDisjointness
open CategoryTheory.Limits

attribute [local instance 2100] Field.toCommRing

omit [CharZero k] in
private theorem strict_prime_over_finite_points {X₁ : Scheme.{u}} (π : X₁ ⟶ Spec (.of k))
    [IsProper π] [SmoothOfRelativeDimension 2 π]
    (q : ρ → (Spec (CommRingCat.of k) ⟶ X₁))
    (hq : ∀ b, q b ≫ π = 𝟙 _)
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k)))
    (D : X₁.IdealSheafData) (hCart : D.IsEffectiveCartier)
    (hInt : IsIntegral D.subscheme) :
    let I₂ : X₁.IdealSheafData := ⨅ r, (q r).ker
    let S := (I₂.blowupMap D.subschemeι).ker
    ∃ (_hCart : D.IsEffectiveCartier) (hi : IsIntegral D.subscheme),
      let _ : IsIntegral D.subscheme := hi
      D.subschemeι (genericPoint D.subscheme) ∉ I₂.support ∧
      IsIntegral S.subscheme ∧
      ∃ e : (I₂.comap D.subschemeι).blowup ≅ S.subscheme,
        e.hom ≫ S.subschemeι = I₂.blowupMap D.subschemeι := by
  classical
  intro I₂ S
  let _ : IsIntegral D.subscheme := hInt
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
  let _ : IsSeparated π := inferInstance
  let _ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian π
  let ξ := D.subschemeι (genericPoint D.subscheme)
  have hCodim₁ : Order.coheight ξ = 1 := hCart.coheight_subschemeι_genericPoint
  have hCodim₂ (r : ρ) : Order.coheight (q r (⊥ : PrimeSpectrum k)) = 2 := by
    let _ : IsClosedImmersion (q r) := isClosedImmersion_of_comp_eq_id π (q r) (hq r)
    have hRan : Set.range (q r) = {q r (⊥ : PrimeSpectrum k)} := by
      ext x
      constructor
      · rintro ⟨a,rfl⟩
        exact Set.mem_singleton_iff.mpr (congrArg (q r) (Subsingleton.elim a (⊥ : PrimeSpectrum k)))
      · intro hx
        exact ⟨(⊥ : PrimeSpectrum k),(Set.mem_singleton_iff.mp hx).symm⟩
    have hCl : IsClosed ({q r (⊥ : PrimeSpectrum k)} : Set X₁) :=
      hRan ▸ (q r).isClosedEmbedding.isClosed_range
    exact coheight_eq_of_isClosed_of_smoothOfRelativeDimension π hCl
  have hOff : ξ ∉ I₂.support := by
    intro h
    change ξ ∈ ((⨅ i, (q i).ker : X₁.IdealSheafData).support : Set X₁) at h
    rw [marked_support π q hq hDistinct] at h
    obtain ⟨r,a,ha⟩ := Set.mem_iUnion.mp h
    have heq : ξ = q r (⊥ : PrimeSpectrum k) :=
      ha.symm.trans (congrArg (q r) (Subsingleton.elim a (⊥ : PrimeSpectrum k)))
    rw [heq,hCodim₂ r] at hCodim₁
    norm_num at hCodim₁
  let J := I₂.comap D.subschemeι
  have hJ : J.support ≠ ⊤ := by
    intro h
    have hx : genericPoint D.subscheme ∈ J.support :=
      (congrArg (fun Z : Closeds D.subscheme => genericPoint D.subscheme ∈ Z) h).mpr
        (Set.mem_univ _)
    change genericPoint D.subscheme ∈ (I₂.comap D.subschemeι).support at hx
    rw [support_comap] at hx
    exact hOff hx
  let _ : IsIntegral J.blowup := J.isIntegral_blowup hJ
  let r := I₂.blowupMap D.subschemeι
  let _ : IsClosedImmersion r := inferInstanceAs (IsClosedImmersion (I₂.blowupMap D.subschemeι))
  have hS : IsIntegral S.subscheme := IsIntegral.of_isIso r.toImage
  exact ⟨hCart,hInt,hOff,hS,asIso r.toImage,r.toImage_imageι⟩


omit [CharZero k] in
private theorem extract_ordinary_prime {Y : Scheme.{u}} (π₀ : Y ⟶ Spec (.of k))
    [IsProper π₀] [SmoothOfRelativeDimension 2 π₀]
    (m : ι → (Spec (.of k) ⟶ Y)) (hbase : ∀ i, m i ≫ π₀ = 𝟙 _)
    (hD₁ : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) (j : ι) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let D := (m j).ker.comap I.blowupToBase
    D.IsEffectiveCartier ∧ IsIntegral D.subscheme := by
  obtain ⟨_A,_alg,_v,_ρ,_hOpen,_hρ,_eQ,_eS,_hComp,_he,_e,_hPB,hCart,hInt,_η,_hIdeal,_hSupport⟩ :=
    actual_native_official_ordinary_marked_exceptional_prime π₀ m hbase hD₁ j
  exact ⟨hCart,hInt⟩

omit [CharZero k] in
private theorem extract_from_center {Y : Scheme.{u}} (π₀ : Y ⟶ Spec (.of k))
    [IsProper π₀] [SmoothOfRelativeDimension 2 π₀]
    (m : ι → (Spec (.of k) ⟶ Y)) (hbase : ∀ i, m i ≫ π₀ = 𝟙 _)
    (hD₁ : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) (j : ι)
    (I : Y.IdealSheafData) (e : I = ⨅ i, (m i).ker) :
    let D := (m j).ker.comap I.blowupToBase
    D.IsEffectiveCartier ∧ IsIntegral D.subscheme := by
  subst I
  exact extract_ordinary_prime π₀ m hbase hD₁ j

omit [CharZero k] in
private theorem exceptional_prime (p : ι → k × k) (hp : Function.Injective p) (j : ι) :
    let D := (originalPointX₀ (p j).1 (p j).2).ker.comap (originalFiniteProjectiveCenter p).blowupToBase
    D.IsEffectiveCartier ∧ IsIntegral D.subscheme := by
  let π₀ := Proj.toSpecCoeff (grade k)
  let _ : IsProper π₀ := original_projective_plane_to_coefficient_isProper k
  let _ : IsSeparated π₀ := inferInstance
  let _ : SmoothOfRelativeDimension 2 π₀ := EPI.Incidence.Coble.ProperBridge.smooth_space k 2
  let m (i : ι) := originalPointX₀ (p i).1 (p i).2
  have hbase (i : ι) : m i ≫ π₀ = 𝟙 (Spec (CommRingCat.of k)) :=
    originalPointX₀_over_coefficients (p i).1 (p i).2
  have hD₁ : Function.Injective (fun i : ι => m i (⊥ : PrimeSpectrum k)) := by
    intro i i' h
    exact hp (original_point_eq_forces_coordinates (p i).1 (p i).2 (p i').1 (p i').2
      (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k) h)
  exact extract_from_center (Y:=originalPlane k) π₀ m hbase hD₁ j (originalFiniteProjectiveCenter p) rfl

theorem actual_original_finite_two_stage_strict_exception_integrality
    (p : ι → k × k) (hp : Function.Injective p)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let I₁ := originalFiniteProjectiveCenter p
    ∀ j : ι,
    let D := (originalPointX₀ (p j).1 (p j).2).ker.comap I₁.blowupToBase
    let I₂ : I₁.blowup.IdealSheafData := ⨅ r, (q r).ker
    let S := (I₂.blowupMap D.subschemeι).ker
    ∃ (_hCart : D.IsEffectiveCartier) (hInt : IsIntegral D.subscheme),
      let _ : IsIntegral D.subscheme := hInt
      D.subschemeι (genericPoint D.subscheme) ∉ I₂.support ∧
      IsIntegral S.subscheme ∧
      ∃ e : (I₂.comap D.subschemeι).blowup ≅ S.subscheme,
        e.hom ≫ S.subschemeι = I₂.blowupMap D.subschemeι := by
  intro I₁ j
  have h := actual_original_finite_first_geometry p hp
  let _ : IsProper (originalGlobalFirstGround p) := h.2.1
  let _ : SmoothOfRelativeDimension 2 (originalGlobalFirstGround p) := h.2.2
  have a := exceptional_prime p hp j
  exact strict_prime_over_finite_points (originalGlobalFirstGround p) q hq hDistinct
    ((originalPointX₀ (p j).1 (p j).2).ker.comap I₁.blowupToBase) a.1 a.2

end
end BiranII.OriginalFiniteTwoStageStrictExceptionPrimeIntegrality
