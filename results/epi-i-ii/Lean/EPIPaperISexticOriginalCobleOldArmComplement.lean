import EPIPaperISexticOriginalCobleOldPlaneCenterBridge
import EPIPaperIOriginalX0WeightedSupport
import EPIPaperIActualOriginalTenCenterRelativeGlue

/-! Identify the right Cartesian component of the glued scheme over the punctured sextic plane
with the same ten E₀ centres. This is a statement about the restricted scheme. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.ActualPlaneChartZero.NativeScheme (originalPlane)
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark (originalPointX₀)
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase (centerComplement)
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeGlue
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleOldRosterA (k : Fin 10) : K :=
  originalCobleMarkedPlaneCoordinate K (originalCobleFinTenOrder k) 0
def originalCobleOldRosterB (k : Fin 10) : K :=
  originalCobleMarkedPlaneCoordinate K (originalCobleFinTenOrder k) 1

def originalCobleOldCenterIdeal : (originalPlane K).IdealSheafData :=
  ⨅ k : Fin 10, (originalPointX₀ (originalCobleOldRosterA K k) (originalCobleOldRosterB K k)).ker

private theorem oldPoint_apply (i : ActualE0PairIndex) (t : Spec (CommRingCat.of K)) :
    originalPointX₀ (originalCobleMarkedPlaneCoordinate K i 0) (originalCobleMarkedPlaneCoordinate K i 1) t =
      originalCobleMarkedPlanePoint K i := by
  let _ : Subsingleton (Spec (CommRingCat.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  let j := literalSexticOriginalQuotientToPlane K
  let q := originalY0MarkedFieldPoint K i
  let z := originalY0FieldOrigin K
  have ht : t = z := Subsingleton.elim _ _
  calc
    _ = (q ≫ j) t := congrArg (fun f : Spec (CommRingCat.of K) ⟶ originalPlane K => f t)
      (originalCobleMarkedFieldPoint_old_plane K i).symm
    _ = (q ≫ j) z := congrArg (fun x : Spec (CommRingCat.of K) => (q ≫ j) x) ht
    _ = j (q z) := Scheme.Hom.comp_apply q j z
    _ = _ := congrArg j (originalY0MarkedFieldPoint_read K i)

theorem originalCobleOldCenter_support_eq :
    ((originalCobleOldCenterIdeal K).support : Set (originalPlane K)) =
      Set.range (originalCobleMarkedPlanePoint K) := by
  have h :
      ((originalCobleOldCenterIdeal K).support : Set (originalPlane K)) =
        {x | ∃ k : Fin 10, (1 : ℕ) ≠ 0 ∧
          x ∈ Set.range (originalPointX₀ (originalCobleOldRosterA K k) (originalCobleOldRosterB K k))} := by
    simpa only [pow_one,originalCobleOldCenterIdeal] using
      EPIPaperI.OriginalX0WeightedSupport.original_weightedIntersection_support_exact
        (originalCobleOldRosterA K) (originalCobleOldRosterB K) (fun _ : Fin 10 => (1 : ℕ))
  rw [h]
  ext x
  constructor
  · rintro ⟨k, _hk, t, ht⟩
    exact ⟨originalCobleFinTenOrder k,
      (oldPoint_apply K (originalCobleFinTenOrder k) t).symm.trans ht⟩
  · rintro ⟨i, rfl⟩
    let k := originalCobleFinTenOrder.symm i
    have hk : originalCobleFinTenOrder k = i := originalCobleFinTenOrder.apply_symm_apply i
    refine ⟨k, by decide, originalY0FieldOrigin K, ?_⟩
    exact (oldPoint_apply K (originalCobleFinTenOrder k) (originalY0FieldOrigin K)).trans
      (congrArg (originalCobleMarkedPlanePoint K) hk)

theorem originalCobleOldCenter_complement_eq :
    centerComplement (originalCobleOldCenterIdeal K) = originalCobleMarkedPlaneComplement K := by
  ext x
  change x ∉ ((originalCobleOldCenterIdeal K).support : Set (originalPlane K)) ↔
    x ∉ Set.range (originalCobleMarkedPlanePoint K)
  rw [originalCobleOldCenter_support_eq]

abbrev OriginalCobleGluedOldArm :=
  originalTwoOpenGlued (originalCobleOldRosterA K) (originalCobleOldRosterB K)
    (originalCobleOldCenterIdeal K) rfl

abbrev originalCobleGluedOldProjection : OriginalCobleGluedOldArm K ⟶ originalPlane K :=
  originalTwoOpenProjection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
    (originalCobleOldCenterIdeal K) rfl

/-- It is the actual scheme restriction of the verified glued projection
over the same punctured plane, not a separate isomorphic open. -/
theorem originalCobleGluedOldProjection_restrict_isIso :
    IsIso (morphismRestrict (originalCobleGluedOldProjection K)
      (originalCobleMarkedPlaneComplement K)) := by
  let π := originalCobleGluedOldProjection K
  let U : (originalPlane K).Opens := centerComplement (originalCobleOldCenterIdeal K)
  let i := Scheme.Opens.ι (X := originalPlane K) U
  let f := morphismRestrict π U
  let j := originalTwoOpenRight (originalCobleOldRosterA K) (originalCobleOldRosterB K)
    (originalCobleOldCenterIdeal K) rfl
  have h₀ : IsPullback (𝟙 (Scheme.Opens.toScheme (X := originalPlane K) U)) j i π :=
    originalTwoOpen_right_cartesian (originalCobleOldRosterA K) (originalCobleOldRosterB K)
      (originalCobleOldCenterIdeal K) rfl
  have h₁ : IsPullback f (π ⁻¹ᵁ U).ι i π := isPullback_morphismRestrict π U
  let e : (π ⁻¹ᵁ U).toScheme ≅ (Scheme.Opens.toScheme (X := originalPlane K) U) := h₁.isoPullback ≪≫ h₀.isoPullback.symm
  have he₀ : h₀.isoPullback.inv = pullback.fst i π :=
    (Category.comp_id _).symm.trans h₀.isoPullback_inv_fst
  have he : e.hom = f :=
    (congrArg (fun z : pullback i π ⟶ (Scheme.Opens.toScheme (X := originalPlane K) U) => h₁.isoPullback.hom ≫ z) he₀).trans
      h₁.isoPullback_hom_fst
  have hiso : IsIso f := (congrArg (fun z => IsIso z) he).mp inferInstance
  exact (congrArg (fun V : (originalPlane K).Opens => IsIso (morphismRestrict π V))
    (originalCobleOldCenter_complement_eq K)).mp hiso

def originalCobleGluedOldComplementIso :
    ((originalCobleGluedOldProjection K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K).toScheme ≅
      (originalCobleMarkedPlaneComplement K).toScheme := by
  let f := morphismRestrict (originalCobleGluedOldProjection K)
    (originalCobleMarkedPlaneComplement K)
  let _ : IsIso f := originalCobleGluedOldProjection_restrict_isIso K
  exact asIso f

theorem originalCobleGluedOldComplementIso_hom :
    (originalCobleGluedOldComplementIso K).hom =
      morphismRestrict (originalCobleGluedOldProjection K)
        (originalCobleMarkedPlaneComplement K) := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
