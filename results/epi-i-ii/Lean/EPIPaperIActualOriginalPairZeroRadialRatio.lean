import EPIPaperIActualOriginalMarkedPairNormalizedLine
import EPI.BridgeOld
import EPI.SlowContactsDirections

/-! The literal original radial coordinate at mark zero divided by the
included binary pair generator. This is regular on the same common
front/axis overlap and is calibrated at both original endpoints. -/
namespace EPI.Incidence.Coble.FirstNormalNativeConductor
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble EPI.Incidence.Coble.ProjectiveMarks
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.FirstNormalNativeLine
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] (e : FieldOfDefinition →+* K)
private abbrev G := markedBinaryGrade K
private abbrev F₀ := markedSexticForm K e 0
private abbrev D := originalFrontConductorOverlapDehom K e
private abbrev φ := originalFrontConductorOverlapPlaneMap K e
private abbrev S := OriginalFrontConductorOverlap K e
private abbrev den := originalFrontConductorOverlapDen K e
private abbrev p₀ := actualOriginalMarkedPairForm K e (0 : Ten)
private abbrev B := MvPolynomial (Fin 2) K

theorem actual_original_marked_pair_zero_polynomial :
    p₀ K e = -((X 0 : B K) * X 1) := by
  have h : ordered (0 : Ten) = none := rfl
  simp [p₀,actualOriginalMarkedPairForm,NormalBase.pair,NormalBase.line,NormalBase.param,
    h,Image.branch,Image.vanishAt]

/-- The exact two stripped degree-four old plane forms, with the sign
of the literal zero-node pair retained. -/
def actualOriginalPairZeroQuotientForm (k : Fin 2) : B K :=
  if k = 0 then -Image.U (point e) else -Image.W (point e)

private abbrev Q := actualOriginalPairZeroQuotientForm K e
private theorem qGrade (k : Fin 2) : Q K e k ∈ G K 4 := by
  fin_cases k
  · exact (mem_homogeneousSubmodule _ _).mpr (Bridge.u_hom (point e)).neg
  · exact (mem_homogeneousSubmodule _ _).mpr (Bridge.w_hom (point e)).neg

theorem actual_original_marked_pair_zero_factor (k : Fin 2) :
    markedSexticForm K e k.succ = p₀ K e * Q K e k := by
  rw [actual_original_marked_pair_zero_polynomial K e]
  fin_cases k
  · exact (Image.factor_y (point e)).trans (by simp [Q,actualOriginalPairZeroQuotientForm])
  · exact (Image.factor_z (point e)).trans (by simp [Q,actualOriginalPairZeroQuotientForm])

private theorem denGrade (a : Fin 2) : den K e a ∈ G K 7 :=
  SetLike.mul_mem_graded (markedSexticForm_grade K e 0) (ProjCoordinates.lin K a)

private theorem numeratorGrade (a k : Fin 2) : Q K e k * (X a)^3 ∈ G K 7 :=
  SetLike.mul_mem_graded (qGrade K e k) (SetLike.pow_mem_graded 3 (ProjCoordinates.lin K a))

/-- Actual homogeneous ratio in the same overlap ring:
(-U_k) X_a^3 / (V₀ X_a). -/
def actualOriginalPairZeroRadialRatio (a k : Fin 2) : S K e a :=
  Away.mk (G K) (denGrade K e a) 1 (Q K e k * (X a)^3)
    (by simpa only [one_nsmul] using numeratorGrade K e a k)

private theorem pairGrade : p₀ K e ∈ G K 2 :=
  (mem_homogeneousSubmodule _ _).mpr (NormalBase.pair_deg (point e) 0)

private def pairBinary (a : Fin 2) : ProjCoordinates.LocalizationAt K a :=
  Away.mk (G K) (ProjCoordinates.lin K a) 2 (p₀ K e)
    (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using pairGrade K e)

/-- The coefficient of the included pair on the actual binary axis frame
X_a^2, then restricted to the original overlap. -/
theorem actual_original_marked_pair_zero_inclusion_coefficient (a : Fin 2) :
    D K e a (p₀ K e) = originalFrontConductorOverlapFromBinary K e a (pairBinary K e a) := by
  change originalFrontConductorOverlapFromBinary K e a
    ((ProjCoordinates.normalized K a).comp (ProjCoordinates.dehom K a) (p₀ K e)) = _
  rw [ProjCoordinates.composite]
  have h := MvPolynomial.IsHomogeneous.aeval_awayXRatio (NormalBase.pair_deg (point e) 0) a
  change aeval (TauCeti.MvPolynomial.awayXRatio (R:=K) a) (p₀ K e) = pairBinary K e a at h
  exact congrArg (originalFrontConductorOverlapFromBinary K e a) h

private theorem pairVal (a : Fin 2) :
    (D K e a (p₀ K e)).val = Localization.mk (p₀ K e * (F₀ K e)^2)
      (⟨(den K e a)^2,⟨2,rfl⟩⟩ : Submonoid.powers (den K e a)) := by
  rw [actual_original_marked_pair_zero_inclusion_coefficient K e a]
  change (awayMap (G K) (markedSexticForm_grade K e 0)
    (show den K e a = (X a : B K) * F₀ K e from mul_comm _ _)
    (pairBinary K e a)).val = _
  simp only [pairBinary,HomogeneousLocalization.awayMap_mk,Away.val_mk]

private theorem radialVal (a k : Fin 2) :
    (φ K e a (X k)).val =
      Localization.mk (markedSexticForm K e k.succ * X a)
        (⟨den K e a,⟨1,pow_one _⟩⟩ : Submonoid.powers (den K e a)) := by
  have hidx : (0 : Fin 3).succAbove k = k.succ := by fin_cases k <;> rfl
  have hφ : φ K e a (X k) = originalFrontConductorOverlapFromForm K e a
      (markedSexticFormRatio K e 0 k.succ) := by
    change originalFrontConductorOverlapFromForm K e a
      (markedSexticAffineCoordinates K e 0 (X k)) = _
    rw [markedSexticAffineCoordinates,aeval_X,hidx]
  rw [hφ]
  change (awayMap (G K) (ProjCoordinates.lin K a) rfl
    (markedSexticFormRatio K e 0 k.succ)).val = _
  simp only [markedSexticFormRatio,HomogeneousLocalization.awayMap_mk,Away.val_mk,pow_one]

/-- This is actual division of the plane radial coordinate by the
normalized zero-node pair in the native overlap, not pointwise
cancellation of two vanishing values. -/
theorem actual_original_marked_pair_zero_radial_ratio (a k : Fin 2) :
    D K e a (p₀ K e) * actualOriginalPairZeroRadialRatio K e a k = φ K e a (X k) := by
  have hr : (actualOriginalPairZeroRadialRatio K e a k).val =
      Localization.mk (Q K e k * (X a)^3)
        (⟨den K e a,⟨1,pow_one _⟩⟩ : Submonoid.powers (den K e a)) := by
    simp only [actualOriginalPairZeroRadialRatio,Away.val_mk,pow_one]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul,pairVal K e a,hr,radialVal K e a k,
    Localization.mk_mul,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul]
  rw [actual_original_marked_pair_zero_factor K e k]
  unfold den originalFrontConductorOverlapDen
  ring

/-- Literal axis of the old normalized branch at mark zero. -/
def actualOriginalPairZeroEndpointAxis : Bool → Fin 2
  | false => 1
  | true => 0
private abbrev a₀ := actualOriginalPairZeroEndpointAxis
private abbrev endpoint (b : Bool) := Image.branch (point e) (none,b)

private theorem endpointDen (b : Bool) :
    MvPolynomial.eval (endpoint K e b) (den K e (a₀ b)) =
      if b then 1 else point e 0 := by
  cases b
  · change MvPolynomial.eval ![0,1] (Image.V (point e) 0 * X (1 : Fin 2)) = point e 0
    simp [Cusp.v_start]
  · change MvPolynomial.eval ![1,0] (Image.V (point e) 0 * X (0 : Fin 2)) = 1
    simp [Cusp.v_end]

private theorem endpointDen_unit (b : Bool) :
    IsUnit (MvPolynomial.eval (endpoint K e b) (den K e (a₀ b))) := by
  rw [endpointDen K e b]
  cases b
  · exact isUnit_iff_ne_zero.mpr (opens e).base
  · exact isUnit_one

private theorem endpointNum (b : Bool) (k : Fin 2) :
    MvPolynomial.eval (endpoint K e b) (Q K e k * (X (a₀ b))^3) =
      -SlowContacts.endVector (point e) b k := by
  cases b <;> fin_cases k <;>
    norm_num [a₀,actualOriginalPairZeroEndpointAxis,endpoint,Image.branch,Q,
      actualOriginalPairZeroQuotientForm,Image.U,Image.W,SlowContacts.endVector]

def actualOriginalPairZeroEndpointEval (b : Bool) : S K e (a₀ b) →+* K :=
  Away.lift (G K) (MvPolynomial.eval (endpoint K e b)) (endpointDen_unit K e b)

theorem actual_original_marked_pair_zero_radial_endpoint_value (b : Bool) (k : Fin 2) :
    actualOriginalPairZeroEndpointEval K e b (actualOriginalPairZeroRadialRatio K e (a₀ b) k) =
      -SlowContacts.endVector (point e) b k / (if b then 1 else point e 0) := by
  change Away.lift (G K) (MvPolynomial.eval (endpoint K e b)) (endpointDen_unit K e b)
    (actualOriginalPairZeroRadialRatio K e (a₀ b) k) = _
  rw [actualOriginalPairZeroRadialRatio,Away.lift_mk]
  simp only [pow_one,Units.val_inv_eq_inv_val,IsUnit.unit_spec,endpointNum,endpointDen,div_eq_mul_inv]

private theorem axisUnit (b : Bool) : IsUnit (MvPolynomial.eval (endpoint K e b) (X (a₀ b))) := by
  cases b <;> simp [a₀,actualOriginalPairZeroEndpointAxis,endpoint,Image.branch]

theorem actual_original_marked_pair_zero_endpoint_arrow (b : Bool) :
    Spec.map (CommRingCat.ofHom (actualOriginalPairZeroEndpointEval K e b)) ≫
      Proj.awayι (G K) (den K e (a₀ b)) (denGrade K e (a₀ b)) (by decide : 0 < 7) =
    Spec.map (CommRingCat.ofHom (Away.lift (G K) (MvPolynomial.eval (endpoint K e b)) (axisUnit K e b))) ≫
      Proj.awayι (G K) (X (a₀ b)) (ProjCoordinates.lin K (a₀ b)) Nat.one_pos :=
  Proj.SpecMap_awayLift_awayι_eq (MvPolynomial.eval (endpoint K e b))
    (denGrade K e (a₀ b)) (by decide : 0 < 7) (ProjCoordinates.lin K (a₀ b)) Nat.one_pos
    (endpointDen_unit K e b) (axisUnit K e b)

end
end EPI.Incidence.Coble.FirstNormalNativeConductor
