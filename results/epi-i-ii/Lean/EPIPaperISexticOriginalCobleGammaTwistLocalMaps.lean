import EPIPaperISexticOriginalCobleGammaSexticFrameTransition
import EPIPaperISexticOriginalCobleGammaPlaneActualSectionRatios

/-! The local maps on the same three plane opens for the original
sextic map: the coefficient of the degree-d target coordinate frame
acts on the literal degree-6d source frame. These are native linear
maps, compatible on inclusions and all overlaps. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ProjHomogeneousSectionFrame
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

abbrev gammaTargetTwist (d : ℕ) := Proj.twistingSheaf (planeGrade K) (d : ℤ)
abbrev gammaBinaryTwist (d : ℕ) := Proj.twistingSheaf (grade K) ((6*d : ℕ) : ℤ)
abbrev gammaPushedTwist (d : ℕ) :=
  (Scheme.Modules.pushforward (literalSexticOriginalToPlane K)).obj (gammaBinaryTwist K d)

private theorem targetPower_grade (i : Fin 3) (d : ℕ) : (planeY K i)^d ∈ planeGrade K d := by
  simpa only [Nat.one_mul] using homogeneousPower_degree (planeGrade K) (planeY_grade K i) d
abbrev gammaTargetCoordinateFrame (i : Fin 3) (d : ℕ) (V : (Proj (planeGrade K)).Opens) :
    Γ(gammaTargetTwist K d,V) :=
  homogeneousFrame (planeGrade K) ((planeY K i)^d) (targetPower_grade K i d) V

abbrev gammaLocalTargetFrame (i : Fin 3) (d : ℕ) {V : (Proj (planeGrade K)).Opens}
    (hV : V ≤ literalGammaPlaneOpen K i) :
    Γ(Proj (planeGrade K),V) ≃ₗ[Γ(Proj (planeGrade K),V)] Γ(gammaTargetTwist K d,V) :=
  homogeneousFrameLinearEquiv (planeGrade K) ((planeY K i)^d) (targetPower_grade K i d)
    (fun x hx hn => hV hx (x.isPrime.mem_of_pow_mem d hn))

abbrev gammaLocalSourceFrame (i : Fin 3) (d : ℕ) (V : (Proj (planeGrade K)).Opens) :
    Γ(gammaPushedTwist K d,V) :=
  originalCobleSexticSourcePowerFrame K i d ((literalSexticOriginalToPlane K) ⁻¹ᵁ V)

def gammaTwistLocalMap (i : Fin 3) (d : ℕ) {V : (Proj (planeGrade K)).Opens}
    (hV : V ≤ literalGammaPlaneOpen K i) :
    Γ(gammaTargetTwist K d,V) →ₗ[Γ(Proj (planeGrade K),V)] Γ(gammaPushedTwist K d,V) :=
  (LinearMap.toSpanSingleton _ _ (gammaLocalSourceFrame K i d V)).comp
    (gammaLocalTargetFrame K i d hV).symm.toLinearMap

theorem gammaTwistLocalMap_targetFrame (i : Fin 3) (d : ℕ) {V : (Proj (planeGrade K)).Opens}
    (hV : V ≤ literalGammaPlaneOpen K i) :
    gammaTwistLocalMap K i d hV (gammaTargetCoordinateFrame K i d V) = gammaLocalSourceFrame K i d V := by
  let e := gammaLocalTargetFrame K i d hV
  have h : e 1 = gammaTargetCoordinateFrame K i d V :=
    homogeneousFrameLinearEquiv_one (planeGrade K) ((planeY K i)^d) (targetPower_grade K i d) _
  change e.symm (gammaTargetCoordinateFrame K i d V) • gammaLocalSourceFrame K i d V = _
  rw [← h,e.symm_apply_apply]
  exact one_smul (Γ(Proj (planeGrade K),V)) _

theorem gammaTwistLocalMap_restrict (i : Fin 3) (d : ℕ)
    {V W : (Proj (planeGrade K)).Opens} (j : V ⟶ W)
    (hV : V ≤ literalGammaPlaneOpen K i) (hW : W ≤ literalGammaPlaneOpen K i)
    (s : Γ(gammaTargetTwist K d,W)) :
    gammaTwistLocalMap K i d hV ((gammaTargetTwist K d).presheaf.map j.op s) =
      (gammaPushedTwist K d).presheaf.map j.op (gammaTwistLocalMap K i d hW s) := by
  let e := gammaLocalTargetFrame K i d hW
  let a := e.symm s
  have hs : s = a • gammaTargetCoordinateFrame K i d W := (e.apply_symm_apply s).symm
  have hT : (gammaTargetTwist K d).presheaf.map j.op (gammaTargetCoordinateFrame K i d W) = gammaTargetCoordinateFrame K i d V :=
    homogeneousFrame_restrict (planeGrade K) (targetPower_grade K i d) j
  let ν := literalSexticOriginalToPlane K
  have hS : (gammaPushedTwist K d).presheaf.map j.op (gammaLocalSourceFrame K i d W) =
      gammaLocalSourceFrame K i d V :=
    homogeneousFrame_restrict (grade K) (homogeneousPower_degree (grade K) (forms_grade K i) d)
      ((Opens.map ν.base).map j)
  rw [hs, Scheme.Modules.map_smul, hT, _root_.map_smul, gammaTwistLocalMap_targetFrame,
    _root_.map_smul, gammaTwistLocalMap_targetFrame, Scheme.Modules.map_smul, hS]

private def pulledTargetRatio (i j : Fin 3) (d : ℕ) (V : (Proj (planeGrade K)).Opens)
    (hi : V ≤ literalGammaPlaneOpen K i) : Γ(Proj (planeGrade K),V) :=
  ((Proj (planeGrade K)).presheaf.map (homOfLE hi).op
    (Proj.awayToSection (planeGrade K) (planeY K i) (literalTargetRatio K i j)))^d

private theorem physicalRatio_restrict (i j : Fin 3) (d : ℕ) (V : (Proj (planeGrade K)).Opens)
    (hi : V ≤ literalGammaPlaneOpen K i) :
    let ν := literalSexticOriginalToPlane K
    let hVi : ν ⁻¹ᵁ V ≤ literalGammaSourceOpen K i :=
      (((Opens.map ν.base).map (homOfLE hi)).le).trans (literalSexticOriginalToPlane_full_preimage K i).le
    (ν.app V).hom (pulledTargetRatio K i j d V hi) =
      (((Proj (grade K)).presheaf.map (homOfLE hVi).op).hom
        ((Proj.awayToSection (grade K) (forms K i)).hom (formRatio K i j)))^d := by
  intro ν hVi
  let p := Proj.awayToSection (planeGrade K) (planeY K i)
  let q := Proj.awayToSection (grade K) (forms K i)
  let hp := literalGamma_sourceChart_le_planePreimage K i
  let R := (Proj (planeGrade K)).presheaf.map (homOfLE hi).op
  let S := (Proj (grade K)).presheaf.map (homOfLE hVi).op
  have hc : R ≫ ν.app V = ν.appLE (literalGammaPlaneOpen K i) (literalGammaSourceOpen K i) hp ≫ S := by
    rw [Scheme.Hom.app_eq_appLE,Scheme.Hom.map_appLE,Scheme.Hom.appLE_map]
  have h := congrArg
    (fun r : Γ(Proj (planeGrade K),literalGammaPlaneOpen K i) ⟶ Γ(Proj (grade K),ν ⁻¹ᵁ V) =>
      r.hom (p.hom (literalTargetRatio K i j))) hc
  have h₁ := literalGamma_plane_actual_section_ratio_power K i j 1
  simp only [pow_one] at h₁
  have h₂ : (ν.app V).hom (R.hom (p.hom (literalTargetRatio K i j))) =
      S.hom (q.hom (formRatio K i j)) := h.trans (congrArg S.hom h₁)
  exact (map_pow (ν.app V).hom _ d).trans (congrArg (fun a => a^d) h₂)

theorem gammaTwistLocalMap_all_targetFrames (i j : Fin 3) (d : ℕ)
    (V : (Proj (planeGrade K)).Opens) (hi : V ≤ literalGammaPlaneOpen K i) :
    gammaTwistLocalMap K i d hi (gammaTargetCoordinateFrame K j d V) =
      gammaLocalSourceFrame K j d V := by
  let c := pulledTargetRatio K i j d V hi
  have hTarget : gammaTargetCoordinateFrame K j d V = c • gammaTargetCoordinateFrame K i d V := by
    have h (D : ℕ) (hD : 1*d = D)
        (hiD : (planeY K i)^d ∈ planeGrade K D) (hjD : (planeY K j)^d ∈ planeGrade K D) :
        homogeneousFrame (planeGrade K) ((planeY K j)^d) hjD V =
          c • homogeneousFrame (planeGrade K) ((planeY K i)^d) hiD V := by
      subst D
      exact homogeneousPower_frame_transition (planeGrade K) (planeY_grade K i) (planeY_grade K j) d V hi
    exact h d (Nat.one_mul d) (targetPower_grade K i d) (targetPower_grade K j d)
  let ν := literalSexticOriginalToPlane K
  have hVi : ν ⁻¹ᵁ V ≤ literalGammaSourceOpen K i :=
    (((Opens.map ν.base).map (homOfLE hi)).le).trans (literalSexticOriginalToPlane_full_preimage K i).le
  have hSource : gammaLocalSourceFrame K j d V = c • gammaLocalSourceFrame K i d V := by
    change originalCobleSexticSourcePowerFrame K j d (ν ⁻¹ᵁ V) =
      (ν.app V).hom c • originalCobleSexticSourcePowerFrame K i d (ν ⁻¹ᵁ V)
    rw [physicalRatio_restrict K i j d V hi]
    exact original_Coble_sextic_source_power_frame_transition K i j d _ hVi
  rw [hTarget,_root_.map_smul,gammaTwistLocalMap_targetFrame, ← hSource]

theorem gammaTwistLocalMap_agree (i j : Fin 3) (d : ℕ) (V : (Proj (planeGrade K)).Opens)
    (hi : V ≤ literalGammaPlaneOpen K i) (hj : V ≤ literalGammaPlaneOpen K j)
    (s : Γ(gammaTargetTwist K d,V)) : gammaTwistLocalMap K i d hi s = gammaTwistLocalMap K j d hj s := by
  let e := gammaLocalTargetFrame K j d hj
  let a := e.symm s
  have hs : s = a • gammaTargetCoordinateFrame K j d V := (e.apply_symm_apply s).symm
  rw [hs, _root_.map_smul, _root_.map_smul, gammaTwistLocalMap_targetFrame, gammaTwistLocalMap_all_targetFrames]

end EPIPaperISexticProj.E0AlgebraicSpecialization
