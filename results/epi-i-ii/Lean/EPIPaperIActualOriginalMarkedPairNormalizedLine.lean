import EPIPaperIActualOriginalMarkedPairGlobalIdeal
import EPIPaperIActualOriginalFirstConductorSquareLine
import EPIActualNativeCartierLinePullbackInclusion
import EPIEllipticNodeWeights

/-! Each actual old exceptional ideal gives a degree-minus-two line on
the same normalized strict sextic. Keep the native inclusion and the
two finite-node endpoint values needed by the original period multiplier.
No assertion of Tate uniformization is made here. -/
namespace EPI.Incidence.Coble.FirstNormalNativeConductor
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData EPI.ProjNegativeHomogeneousMultiplication
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.FirstNormalNativeLine
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.LocalDisk
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] (e : FieldOfDefinition →+* K)

theorem actual_original_marked_binary_pair_cartier (j : Ten) :
    (actualOriginalMarkedPairIdeal K e j).IsEffectiveCartier := by
  intro x
  have hcover : (⨆ i : Fin 2, Proj.basicOpen (markedBinaryGrade K) (X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (markedBinaryGrade K) X (irrelevant_eq_span_X (Fin 2) K).le
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hcover.ge (Opens.mem_top x))
  let k := ProjCoordinates.inclusion K i
  let U : (ProjCoordinates.space K 1).affineOpens :=
    ⟨k ''ᵁ ⊤,(isAffineOpen_top _).image_of_isOpenImmersion k⟩
  have hU : U.val = Proj.basicOpen (markedBinaryGrade K) (X i) :=
    (k.image_top_eq_opensRange).trans (ProjCoordinates.inclusion_range K i)
  obtain ⟨hI,ha⟩ :=
    actual_original_first_binary_homogeneous_chart_principal_regular K
      (NormalBase.pair_deg (point e) j) (NormalBase.pair_ne (point e) j) i
  exact ⟨U,hU.symm ▸ hi,_,ha,hI⟩

variable [CharZero K]
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {V : LocalDisk.Cover Y s}

/-- The native original exceptional divisor inclusion on the fixed
normalized strict sextic, for each of its actual marked points. -/
theorem actual_original_marked_normalized_exceptional_pair_line
    (E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hν : (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
      actualOriginalMarkedSexticToPlane K e) (i : Ten) :
    let j : ProjCoordinates.space K 1 ⟶ central e := E.inv ≫ (FiberEquation.center V).subschemeι
    let H := ExceptionalWeight.point (specialList e) i
    ∃ b : Proj.twistingSheaf (markedBinaryGrade K) (-2) ≅
        (Scheme.Modules.pullback j).obj H.sheaf,
      b.hom ≫ (Scheme.Modules.pullback j).map H.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso j).hom =
          negativeHomogeneousMultiplication (markedBinaryGrade K) (D := 2)
            (actualOriginalMarkedPairForm K e i)
            ((mem_homogeneousSubmodule _ _).mpr (NormalBase.pair_deg (point e) i)) := by
  let j : ProjCoordinates.space K 1 ⟶ central e := E.inv ≫ (FiberEquation.center V).subschemeι
  let H := ExceptionalWeight.point (specialList e) i
  let C := actualOriginalMarkedPairIdeal K e i
  have hEq : H.comap j = C := actual_original_marked_pair_exceptional_comap K e E hν i
  have d : Separated (specialList e) := by
    intro a b hab
    have hn : specialList e a ≠ specialList e b := by
      intro h
      exact hab (sites_injective e (Prod.ext (congrFun h 0) (congrFun h 1)))
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
    exact ⟨k,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hk.symm)⟩
  have hH : H.IsEffectiveCartier := (ExceptionalWeight.one_component d i).isEffectiveCartier
  have hC : C.IsEffectiveCartier := actual_original_marked_binary_pair_cartier K e i
  obtain ⟨a,ha⟩ := actual_original_first_binary_homogeneous_ideal_is_negative_twist K
    (NormalBase.pair_deg (point e) i) (NormalBase.pair_ne (point e) i)
  obtain ⟨b,hb⟩ :=
    EPI.ActualNativeCartierLinePullbackInclusion.actual_native_cartier_line_pullback_with_inclusion j H C hEq hH hC a
  exact ⟨b,hb.trans ha⟩

omit [CharZero K] in
/-- The actual polynomial in the inclusion above has these two
normalized endpoint values for each of the nine finite marked nodes,
with the same labels as the original slow-side multiplier. -/
theorem actual_original_marked_pair_finite_endpoint_values (j : Ten) (i : Fin 9)
    (h : ordered j = some i) :
    MvPolynomial.eval ![0,1] (actualOriginalMarkedPairForm K e j) =
        contact (point e) (node i).1 * contact (point e) (node i).2 ∧
      MvPolynomial.eval ![1,0] (actualOriginalMarkedPairForm K e j) = 1 := by
  simp [actualOriginalMarkedPairForm, NormalBase.pair,NormalBase.line,NormalBase.param,
    h,Image.branch,Image.label,Image.vanishAt]

omit [CharZero K] in
theorem actual_original_marked_pair_finite_multiplier (j : Ten) (i : Fin 9)
    (h : ordered j = some i) :
    MvPolynomial.eval ![0,1] (actualOriginalMarkedPairForm K e j) * e (EPI.Elliptic.nodeWeight i) = 2 := by
  rw [(actual_original_marked_pair_finite_endpoint_values K e j i h).1]
  unfold EPI.Elliptic.nodeWeight
  rw [map_div₀,map_ofNat,map_mul]
  change contact (point e) (node i).1 * contact (point e) (node i).2 *
    (2 / (contact (point e) (node i).1 * contact (point e) (node i).2)) = 2
  exact mul_div_cancel₀ _ (mul_ne_zero ((opens e).nonzero _) ((opens e).nonzero _))

end
end EPI.Incidence.Coble.FirstNormalNativeConductor
