import EPIPaperIActualOriginalPairZeroOldEndpointIdentity
import EPIEllipticOldRestriction

/-! Actual same zero-node endpoint readback of the nine individually
labelled exceptional pair generators and the old plane coordinate.
The signed multiplier is read with the original index permutation in
EPI.Elliptic.scalar, not an arbitrary reorder of the multiplicities.
This does not assert a physical annulus transition or its orientation. -/
namespace EPI.Incidence.Coble.FirstNormalNativeConductor
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization Finset
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.FirstNormalNativeLine
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] (e : FieldOfDefinition →+* K)
private abbrev G := markedBinaryGrade K
private abbrev a₀ := actualOriginalPairZeroEndpointAxis
private abbrev S (b : Bool) := OriginalFrontConductorOverlap K e (a₀ b)
private abbrev ep := actualOriginalPairZeroEndpointEval K e
private abbrev den (b : Bool) := originalFrontConductorOverlapDen K e (a₀ b)
private abbrev D (b : Bool) := originalFrontConductorOverlapDehom K e (a₀ b)
private abbrev B := MvPolynomial (Fin 2) K
private abbrev endpoint (b : Bool) := Image.branch (point e) (none,b)

/-- Same actual marked finite label in the convention of the manuscript's
A scalar, whose multiplicities are indexed by (σ i).succ. -/
def actualOriginalFiniteMarkLabel (i : Fin 9) : Fin 9 :=
  (indexOf i).pred (index_ne i)

theorem actual_original_finite_mark_label_succ (i : Fin 9) :
    (actualOriginalFiniteMarkLabel i).succ = indexOf i :=
  Fin.succ_pred _ _

theorem actual_original_finite_mark_label_bijective :
    Function.Bijective actualOriginalFiniteMarkLabel := by
  constructor
  · intro i j h
    have h' := congrArg Fin.succ h
    rw [actual_original_finite_mark_label_succ,actual_original_finite_mark_label_succ] at h'
    have h'' := congrArg ordered h'
    rw [ordered_index,ordered_index] at h''
    exact Option.some.inj h''
  · intro j
    rcases cases_index j.succ with h | ⟨i,h⟩
    · exact False.elim (Fin.succ_ne_zero j h)
    exact ⟨i,Fin.succ_inj.mp ((actual_original_finite_mark_label_succ i).trans h.symm)⟩

/-- Evaluation at the actual zero-node overlap point recovers the
literal polynomial evaluated at its actual normalized axis vector.
Works for every coefficient reused in the signed Picard readback. -/
theorem actual_original_pair_zero_endpoint_dehom_eval (b : Bool) (T : B K) :
    ep K e b (D K e b T) = MvPolynomial.eval (endpoint K e b) T := by
  let f : B K →+* K := MvPolynomial.eval (endpoint K e b)
  have hAxis : f (X (a₀ b)) = 1 := by
    cases b <;> simp [f,endpoint,a₀,actualOriginalPairZeroEndpointAxis,Image.branch]
  have hDen : IsUnit (f (den K e b)) := by
    change IsUnit (f (markedSexticForm K e 0 * X (a₀ b)))
    rw [map_mul,hAxis,mul_one]
    cases b
    · change IsUnit (MvPolynomial.eval ![0,1] (Image.V (point e) 0))
      rw [Cusp.v_start]
      exact isUnit_iff_ne_zero.mpr (opens e).base
    · change IsUnit (MvPolynomial.eval ![1,0] (Image.V (point e) 0))
      rw [Cusp.v_end]
      exact isUnit_one
  have hRaw := Away.lift_comp_awayMap (𝒜:=G K) f (markedSexticForm_grade K e 0)
    (show den K e b = (X (a₀ b) : B K) * markedSexticForm K e 0 from mul_comm _ _)
    hDen (hAxis ▸ isUnit_one)
  have hLift : (ep K e b).comp (originalFrontConductorOverlapFromBinary K e (a₀ b)).toRingHom =
      Away.lift (G K) f (hAxis ▸ isUnit_one) := hRaw
  let z := ((ProjCoordinates.normalized K (a₀ b)).comp (ProjCoordinates.dehom K (a₀ b))) T
  have hz : ep K e b (originalFrontConductorOverlapFromBinary K e (a₀ b) z) =
      Away.lift (G K) f (hAxis ▸ isUnit_one) z := RingHom.congr_fun hLift z
  refine hz.trans ?_
  change Away.lift (G K) f (hAxis ▸ isUnit_one)
    (((ProjCoordinates.normalized K (a₀ b)).comp (ProjCoordinates.dehom K (a₀ b))) T) = f T
  rw [ProjCoordinates.composite]
  exact RingHom.congr_fun (f.lift_comp_aeval_awayXRatio (a₀ b) hAxis) T

private theorem denGrade (b : Bool) : den K e b ∈ G K 7 :=
  SetLike.mul_mem_graded (markedSexticForm_grade K e 0) (ProjCoordinates.lin K (a₀ b))

/-- The same evaluation is an actual native structural section read at
the exact chosen normalized point which OldNodes.slow identifies. -/
theorem actual_original_pair_zero_endpoint_native_dehom_readback (b : Bool) (T : B K) :
    ∃ h : ⊤ ≤ (actualOriginalPairZeroBinaryEndpoint K e b) ⁻¹ᵁ Proj.basicOpen (G K) (den K e b),
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom
        ((actualOriginalPairZeroBinaryEndpoint K e b).appLE (Proj.basicOpen (G K) (den K e b)) ⊤ h
          (Proj.awayToSection (G K) (den K e b) (D K e b T))) =
            MvPolynomial.eval (endpoint K e b) T := by
  let g := Spec.map (CommRingCat.ofHom (ep K e b))
  let j := Proj.awayι (G K) (den K e b) (denGrade K e b) (by decide : 0 < 7)
  have h : ⊤ ≤ (g ≫ j) ⁻¹ᵁ Proj.basicOpen (G K) (den K e b) := by
    have h₀ : j ⁻¹ᵁ Proj.basicOpen (G K) (den K e b) = ⊤ :=
      top_unique (Proj.top_le_awayι_preimage_basicOpen (denGrade K e b) (by decide : 0 < 7))
    rw [Scheme.Hom.comp_preimage,h₀,Scheme.Hom.preimage_top]
  change ∃ h : ⊤ ≤ (g ≫ j) ⁻¹ᵁ Proj.basicOpen (G K) (den K e b),
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom
        ((g ≫ j).appLE (Proj.basicOpen (G K) (den K e b)) ⊤ h
          (Proj.awayToSection (G K) (den K e b) (D K e b T))) = _
  refine ⟨h,?_⟩
  rw [Proj.comp_awayι_appLE_awayToSection (denGrade K e b) (by decide : 0 < 7) g h]
  have hmap :
      ((Scheme.ΓSpecIso (CommRingCat.of (S K e b))).inv ≫ g.appTop) ≫
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom = CommRingCat.ofHom (ep K e b) := by
    rw [Category.assoc,Scheme.ΓSpecIso_naturality,Iso.inv_hom_id_assoc]
  exact (congrArg (fun q : CommRingCat.of (S K e b) ⟶ CommRingCat.of K =>
      q.hom (D K e b T)) hmap).trans (actual_original_pair_zero_endpoint_dehom_eval K e b T)

abbrev actualOriginalNativePlaneEndpointValue (b : Bool) : K :=
  ep K e b (D K e b (markedSexticForm K e 0))

abbrev actualOriginalNativeFinitePairEndpointValue (b : Bool) (i : Fin 9) : K :=
  ep K e b (D K e b (actualOriginalMarkedPairForm K e (indexOf i)))

theorem actual_original_native_plane_endpoint_values :
    actualOriginalNativePlaneEndpointValue K e false = point e 0 ∧
      actualOriginalNativePlaneEndpointValue K e true = 1 :=
  ⟨(actual_original_pair_zero_endpoint_dehom_eval K e false (markedSexticForm K e 0)).trans
      (Cusp.v_start (point e)),
    (actual_original_pair_zero_endpoint_dehom_eval K e true (markedSexticForm K e 0)).trans
      (Cusp.v_end (point e))⟩

theorem actual_original_native_finite_pair_endpoint_values (i : Fin 9) :
    actualOriginalNativeFinitePairEndpointValue K e false i =
        contact (point e) (node i).1 * contact (point e) (node i).2 ∧
      actualOriginalNativeFinitePairEndpointValue K e true i = 1 :=
  ⟨(actual_original_pair_zero_endpoint_dehom_eval K e false
      (actualOriginalMarkedPairForm K e (indexOf i))).trans
      (actual_original_marked_pair_finite_endpoint_values K e (indexOf i) i (ordered_index i)).1,
    (actual_original_pair_zero_endpoint_dehom_eval K e true
      (actualOriginalMarkedPairForm K e (indexOf i))).trans
      (actual_original_marked_pair_finite_endpoint_values K e (indexOf i) i (ordered_index i)).2⟩

def actualOriginalNativePeriodValue : K :=
  actualOriginalNativePlaneEndpointValue K e false /
    (8 * actualOriginalNativePlaneEndpointValue K e true)

def actualOriginalNativeNodeWeightValue (i : Fin 9) : K :=
  2 * actualOriginalNativeFinitePairEndpointValue K e true i /
    actualOriginalNativeFinitePairEndpointValue K e false i

theorem actual_original_native_period_value :
    actualOriginalNativePeriodValue K e = e EPI.Elliptic.w := by
  rw [actualOriginalNativePeriodValue,(actual_original_native_plane_endpoint_values K e).1,
    (actual_original_native_plane_endpoint_values K e).2,mul_one]
  exact period_map e

theorem actual_original_native_node_weight_value (i : Fin 9) :
    actualOriginalNativeNodeWeightValue K e i = e (EPI.Elliptic.nodeWeight i) := by
  have h : actualOriginalNativeFinitePairEndpointValue K e false i * e (EPI.Elliptic.nodeWeight i) = 2 := by
    change ep K e false (D K e false (actualOriginalMarkedPairForm K e (indexOf i))) * _ = _
    rw [actual_original_pair_zero_endpoint_dehom_eval K e false]
    exact actual_original_marked_pair_finite_multiplier K e (indexOf i) i (ordered_index i)
  have hn : actualOriginalNativeFinitePairEndpointValue K e false i ≠ 0 := by
    rw [(actual_original_native_finite_pair_endpoint_values K e i).1]
    exact mul_ne_zero ((opens e).nonzero _) ((opens e).nonzero _)
  rw [actualOriginalNativeNodeWeightValue,(actual_original_native_finite_pair_endpoint_values K e i).2,mul_one]
  exact (div_eq_iff hn).mpr (h.symm.trans (mul_comm _ _))

/-- Exactly A's signed original inverse-Picard constant convention,
in terms of the native old-frame endpoint readbacks. Both positive and
negative multiplicities retain the actual labels and the adjusted class.
The physical gluing ratio must still be compared with this orientation. -/
theorem actual_original_native_signed_scalar_readback (A : EPI.Incidence.Coble.Div) (n : ℤ) :
    e (EPI.Elliptic.scalar A n actualOriginalFiniteMarkLabel) =
      (actualOriginalNativePeriodValue K e)^((EPI.Elliptic.adjusted A).1 - 2*n) *
      ∏ i : Fin 9, (actualOriginalNativeNodeWeightValue K e i)^
        ((EPI.Elliptic.adjusted A).2 (indexOf i)) := by
  calc
    _ = (e EPI.Elliptic.w)^((EPI.Elliptic.adjusted A).1 - 2*n) *
      ∏ i : Fin 9, (e (EPI.Elliptic.nodeWeight i))^((EPI.Elliptic.adjusted A).2 (indexOf i)) := by
      simp only [EPI.Elliptic.scalar,map_mul,map_prod,map_zpow₀,actual_original_finite_mark_label_succ]
    _ = _ := by
      rw [actual_original_native_period_value K e]
      simp_rw [actual_original_native_node_weight_value K e]

end
end EPI.Incidence.Coble.FirstNormalNativeConductor
