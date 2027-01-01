import EPIPaperISexticOriginalCobleGammaSexticFrameTransition
import EPIPaperIActualOriginalMarkedSexticPlaneSectionRatios

/-! The local maps for the same original Seam marked sextic at Marked.point e,
with the actual original degree-six Image.V forms (not the selected
fixed sextic): degree-d target frame maps to degree-6d actual source. These are native linear
maps, compatible on inclusions and all overlaps. -/
noncomputable section
namespace EPI.Incidence.Coble.FirstNormalNativeLine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open EPI.ProjHomogeneousSectionFrame
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] (e : FieldOfDefinition →+* K)

abbrev markedTargetTwist (d : ℕ) := Proj.twistingSheaf (markedTargetPlaneGrade K) (d : ℤ)
abbrev markedBinaryTwist (d : ℕ) := Proj.twistingSheaf (markedBinaryGrade K) ((6*d : ℕ) : ℤ)
abbrev markedOriginalSexticSourcePowerFrame (i : Fin 3) (d : ℕ) (V : (Proj (markedBinaryGrade K)).Opens) :
    Γ(markedBinaryTwist K d,V) :=
  homogeneousFrame (markedBinaryGrade K) ((markedSexticForm K e i)^d)
    (homogeneousPower_degree (markedBinaryGrade K) (markedSexticForm_grade K e i) d) V

abbrev markedPushedTwist (d : ℕ) :=
  (Scheme.Modules.pushforward (actualOriginalMarkedSexticToPlane K e)).obj (markedBinaryTwist K d)

omit [CharZero K] in
private theorem targetPower_grade (i : Fin 3) (d : ℕ) : (MvPolynomial.X i)^d ∈ markedTargetPlaneGrade K d := by
  simpa only [Nat.one_mul] using homogeneousPower_degree (markedTargetPlaneGrade K) (EPI.Incidence.Coble.ProjCoordinates.lin K i) d
abbrev markedTargetCoordinateFrame (i : Fin 3) (d : ℕ) (V : (Proj (markedTargetPlaneGrade K)).Opens) :
    Γ(markedTargetTwist K d,V) :=
  homogeneousFrame (markedTargetPlaneGrade K) ((MvPolynomial.X i)^d) (targetPower_grade K i d) V

abbrev markedLocalTargetFrame (i : Fin 3) (d : ℕ) {V : (Proj (markedTargetPlaneGrade K)).Opens}
    (hV : V ≤ markedTargetPlaneOpen K i) :
    Γ(Proj (markedTargetPlaneGrade K),V) ≃ₗ[Γ(Proj (markedTargetPlaneGrade K),V)] Γ(markedTargetTwist K d,V) :=
  homogeneousFrameLinearEquiv (markedTargetPlaneGrade K) ((MvPolynomial.X i)^d) (targetPower_grade K i d)
    (fun x hx hn => hV hx (x.isPrime.mem_of_pow_mem d hn))

abbrev markedLocalSourceFrame (i : Fin 3) (d : ℕ) (V : (Proj (markedTargetPlaneGrade K)).Opens) :
    Γ(markedPushedTwist K e d,V) :=
  markedOriginalSexticSourcePowerFrame K e i d ((actualOriginalMarkedSexticToPlane K e) ⁻¹ᵁ V)

def markedTwistLocalMap (i : Fin 3) (d : ℕ) {V : (Proj (markedTargetPlaneGrade K)).Opens}
    (hV : V ≤ markedTargetPlaneOpen K i) :
    Γ(markedTargetTwist K d,V) →ₗ[Γ(Proj (markedTargetPlaneGrade K),V)] Γ(markedPushedTwist K e d,V) :=
  (LinearMap.toSpanSingleton _ _ (markedLocalSourceFrame K e i d V)).comp
    (markedLocalTargetFrame K i d hV).symm.toLinearMap

theorem markedTwistLocalMap_targetFrame (i : Fin 3) (d : ℕ) {V : (Proj (markedTargetPlaneGrade K)).Opens}
    (hV : V ≤ markedTargetPlaneOpen K i) :
    markedTwistLocalMap K e i d hV (markedTargetCoordinateFrame K i d V) = markedLocalSourceFrame K e i d V := by
  let ef := markedLocalTargetFrame K i d hV
  have h : ef 1 = markedTargetCoordinateFrame K i d V :=
    homogeneousFrameLinearEquiv_one (markedTargetPlaneGrade K) ((MvPolynomial.X i)^d) (targetPower_grade K i d) _
  change ef.symm (markedTargetCoordinateFrame K i d V) • markedLocalSourceFrame K e i d V = _
  rw [← h,ef.symm_apply_apply]
  exact one_smul (Γ(Proj (markedTargetPlaneGrade K),V)) _

theorem markedTwistLocalMap_restrict (i : Fin 3) (d : ℕ)
    {V W : (Proj (markedTargetPlaneGrade K)).Opens} (j : V ⟶ W)
    (hV : V ≤ markedTargetPlaneOpen K i) (hW : W ≤ markedTargetPlaneOpen K i)
    (s : Γ(markedTargetTwist K d,W)) :
    markedTwistLocalMap K e i d hV ((markedTargetTwist K d).presheaf.map j.op s) =
      (markedPushedTwist K e d).presheaf.map j.op (markedTwistLocalMap K e i d hW s) := by
  let ef := markedLocalTargetFrame K i d hW
  let a := ef.symm s
  have hs : s = a • markedTargetCoordinateFrame K i d W := (ef.apply_symm_apply s).symm
  have hT : (markedTargetTwist K d).presheaf.map j.op (markedTargetCoordinateFrame K i d W) = markedTargetCoordinateFrame K i d V :=
    homogeneousFrame_restrict (markedTargetPlaneGrade K) (targetPower_grade K i d) j
  let ν := actualOriginalMarkedSexticToPlane K e
  have hS : (markedPushedTwist K e d).presheaf.map j.op (markedLocalSourceFrame K e i d W) =
      markedLocalSourceFrame K e i d V :=
    homogeneousFrame_restrict (markedBinaryGrade K) (homogeneousPower_degree (markedBinaryGrade K) (markedSexticForm_grade K e i) d)
      ((Opens.map ν.base).map j)
  rw [hs, Scheme.Modules.map_smul, hT, _root_.map_smul, markedTwistLocalMap_targetFrame,
    _root_.map_smul, markedTwistLocalMap_targetFrame, Scheme.Modules.map_smul, hS]

private def pulledTargetRatio (i j : Fin 3) (d : ℕ) (V : (Proj (markedTargetPlaneGrade K)).Opens)
    (hi : V ≤ markedTargetPlaneOpen K i) : Γ(Proj (markedTargetPlaneGrade K),V) :=
  ((Proj (markedTargetPlaneGrade K)).presheaf.map (homOfLE hi).op
    (Proj.awayToSection (markedTargetPlaneGrade K) (MvPolynomial.X i) (markedTargetPlaneRatio K i j)))^d

private theorem physicalRatio_restrict (i j : Fin 3) (d : ℕ) (V : (Proj (markedTargetPlaneGrade K)).Opens)
    (hi : V ≤ markedTargetPlaneOpen K i) :
    let ν := actualOriginalMarkedSexticToPlane K e
    let hVi : ν ⁻¹ᵁ V ≤ markedSexticSourceOpen K e i :=
      (((Opens.map ν.base).map (homOfLE hi)).le).trans (actual_original_marked_sextic_to_plane_full_preimage K e i).le
    (ν.app V).hom (pulledTargetRatio K i j d V hi) =
      (((Proj (markedBinaryGrade K)).presheaf.map (homOfLE hVi).op).hom
        ((Proj.awayToSection (markedBinaryGrade K) (markedSexticForm K e i)).hom (markedSexticFormRatio K e i j)))^d := by
  intro ν hVi
  let p := Proj.awayToSection (markedTargetPlaneGrade K) (MvPolynomial.X i)
  let q := Proj.awayToSection (markedBinaryGrade K) (markedSexticForm K e i)
  let hp := marked_source_open_le_target_preimage K e i
  let R := (Proj (markedTargetPlaneGrade K)).presheaf.map (homOfLE hi).op
  let S := (Proj (markedBinaryGrade K)).presheaf.map (homOfLE hVi).op
  have hc : R ≫ ν.app V = ν.appLE (markedTargetPlaneOpen K i) (markedSexticSourceOpen K e i) hp ≫ S := by
    rw [Scheme.Hom.app_eq_appLE,Scheme.Hom.map_appLE,Scheme.Hom.appLE_map]
  have h := congrArg
    (fun r : Γ(Proj (markedTargetPlaneGrade K),markedTargetPlaneOpen K i) ⟶ Γ(Proj (markedBinaryGrade K),ν ⁻¹ᵁ V) =>
      r.hom (p.hom (markedTargetPlaneRatio K i j))) hc
  have h₁ := actual_original_marked_sextic_section_ratio K e i j
  have h₂ : (ν.app V).hom (R.hom (p.hom (markedTargetPlaneRatio K i j))) =
      S.hom (q.hom (markedSexticFormRatio K e i j)) := h.trans (congrArg S.hom h₁)
  exact (map_pow (ν.app V).hom _ d).trans (congrArg (fun a => a^d) h₂)

theorem markedTwistLocalMap_all_targetFrames (i j : Fin 3) (d : ℕ)
    (V : (Proj (markedTargetPlaneGrade K)).Opens) (hi : V ≤ markedTargetPlaneOpen K i) :
    markedTwistLocalMap K e i d hi (markedTargetCoordinateFrame K j d V) =
      markedLocalSourceFrame K e j d V := by
  let c := pulledTargetRatio K i j d V hi
  have hTarget : markedTargetCoordinateFrame K j d V = c • markedTargetCoordinateFrame K i d V := by
    have h (D : ℕ) (hD : 1*d = D)
        (hiD : (MvPolynomial.X i)^d ∈ markedTargetPlaneGrade K D) (hjD : (MvPolynomial.X j)^d ∈ markedTargetPlaneGrade K D) :
        homogeneousFrame (markedTargetPlaneGrade K) ((MvPolynomial.X j)^d) hjD V =
          c • homogeneousFrame (markedTargetPlaneGrade K) ((MvPolynomial.X i)^d) hiD V := by
      subst D
      exact homogeneousPower_frame_transition (markedTargetPlaneGrade K) (EPI.Incidence.Coble.ProjCoordinates.lin K i) (EPI.Incidence.Coble.ProjCoordinates.lin K j) d V hi
    exact h d (Nat.one_mul d) (targetPower_grade K i d) (targetPower_grade K j d)
  let ν := actualOriginalMarkedSexticToPlane K e
  have hVi : ν ⁻¹ᵁ V ≤ markedSexticSourceOpen K e i :=
    (((Opens.map ν.base).map (homOfLE hi)).le).trans (actual_original_marked_sextic_to_plane_full_preimage K e i).le
  have hSource : markedLocalSourceFrame K e j d V = c • markedLocalSourceFrame K e i d V := by
    change markedOriginalSexticSourcePowerFrame K e j d (ν ⁻¹ᵁ V) =
      (ν.app V).hom c • markedOriginalSexticSourcePowerFrame K e i d (ν ⁻¹ᵁ V)
    rw [physicalRatio_restrict K e i j d V hi]
    exact homogeneousPower_frame_transition (markedBinaryGrade K) (markedSexticForm_grade K e i) (markedSexticForm_grade K e j) d _ hVi
  rw [hTarget,_root_.map_smul,markedTwistLocalMap_targetFrame, ← hSource]

theorem markedTwistLocalMap_agree (i j : Fin 3) (d : ℕ) (V : (Proj (markedTargetPlaneGrade K)).Opens)
    (hi : V ≤ markedTargetPlaneOpen K i) (hj : V ≤ markedTargetPlaneOpen K j)
    (s : Γ(markedTargetTwist K d,V)) : markedTwistLocalMap K e i d hi s = markedTwistLocalMap K e j d hj s := by
  let ef := markedLocalTargetFrame K j d hj
  let a := ef.symm s
  have hs : s = a • markedTargetCoordinateFrame K j d V := (ef.apply_symm_apply s).symm
  rw [hs, _root_.map_smul, _root_.map_smul, markedTwistLocalMap_targetFrame, markedTwistLocalMap_all_targetFrames]

end EPI.Incidence.Coble.FirstNormalNativeLine
