import EPIActualNativeFrameChangeUnit
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import BiranIINativeOriginalXZeroPulledTopFrame
import BiranIINativeXZeroAffineJetCoefficient
import BiranIINativePulledLineComposition
import BiranIIOriginalFinitePlaneJetSquare
import BiranIIOriginalMovingDirectionGlobalWeightedRadialFactor

/-! The actual same selected chart and the actual canonical original
Fin3 homogeneous section, read through the very same eQ frame as the
weighted-radial factor. Comparison with the canonical X0 top-ring
linear frame gives ONE unit for all homogeneous forms, not independent
units section by section. -/
namespace BiranII.OriginalMovingDirectionCanonicalUnweightedReadback
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPIOneMarkedRees EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPI.ActualOpenDualFrame
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFinitePlaneJetSquare
open BiranII.NativeOriginalXZeroPulledTopFrame BiranII.NativeXZeroAffineJetCoefficient
open BiranII.NativePullbackTopUnitNaturality

open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- On the actual affine chart, turn the canonical top-ring linear
readout into its actual native unit frame. Then use the already proved
native frame-ratio theorem, not a new coefficient-ratio theorem. -/
private theorem actual_native_top_ring_frame_compare_linear_iso
    {X : Scheme.{u}} [IsAffine X] {M N : X.Modules}
    (e : M ≅ SheafOfModules.unit X.ringCatSheaf) (g : M ≅ N)
    (E : Γ(N,⊤) ≃ₗ[Γ(X,⊤)] Γ(X,⊤)) :
    ∃ u : (Γ(X,⊤))ˣ, ∀ z : Γ(M,⊤),
      E (g.hom.app ⊤ z) =
        (u : Γ(X,⊤)) * (show Γ(X,⊤) from e.hom.app ⊤ z) := by
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let e₀ : O ≅ N := e.symm ≪≫ g
  let _ : O.IsQuasicoherent := inferInstance
  let _ : N.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e₀ inferInstance
  let t := E.symm (1 : Γ(X,⊤))
  let b : O ⟶ N := N.unitHomEquivTop.symm t
  have hb (r : Γ(X,⊤)) : b.app ⊤ r = E.symm r := by
    have h := N.unitHomEquivTop_symm_val_app t (⊤ : X.Opens) r
    change b.app ⊤ r = r • N.presheaf.map (⊤ : X.Opens).leTop.op t at h
    have hTop : (⊤ : X.Opens).leTop.op = 𝟙 (Opposite.op (⊤ : X.Opens)) :=
      Subsingleton.elim _ _
    have hMap : N.presheaf.map (⊤ : X.Opens).leTop.op = 𝟙 Γ(N,⊤) :=
      (congrArg (fun q : Opposite.op (⊤ : X.Opens) ⟶ Opposite.op (⊤ : X.Opens) =>
        N.presheaf.map q) hTop).trans (N.presheaf.map_id _)
    have ht : N.presheaf.map (⊤ : X.Opens).leTop.op t = t :=
      congrArg (fun q : Γ(N,⊤) ⟶ Γ(N,⊤) => q t) hMap
    have h' : b.app ⊤ r = r • t :=
      h.trans (congrArg (fun y : Γ(N,⊤) => r • y) ht)
    have hE := E.symm.map_smul r (1 : Γ(X,⊤))
    change E.symm (r * 1) = r • t at hE
    have hE' : E.symm r = r • t := (congrArg E.symm (mul_one r).symm).trans hE
    exact h'.trans hE'.symm
  have hBij : Function.Bijective ((sectionsFunctor (⊤ : X.Opens)).map b).hom := by
    change Function.Bijective (fun r : Γ(X,⊤) => b.app ⊤ r)
    have hEq : (fun r : Γ(X,⊤) => b.app ⊤ r) = E.symm := funext hb
    rw [hEq]
    exact E.symm.bijective
  let _ : IsIso b := isIso_of_bijective_sectionsFunctor_map_top b hBij
  let e₁ : O ≅ N := asIso b
  obtain ⟨u,hu⟩ := actual_native_frame_change_is_unit e₁ e₀
  refine ⟨u,?_⟩
  intro z
  let r : Γ(X,⊤) := e.hom.app ⊤ z
  have he : e.inv.app ⊤ r = z :=
    congrArg (fun q : M ⟶ M => q.app ⊤ z) e.hom_inv_id
  have hg : e₀.hom.app ⊤ r = g.hom.app ⊤ z :=
    congrArg (fun y : Γ(M,⊤) => g.hom.app ⊤ y) he
  have hc := congrArg (fun q : O ⟶ N => q.app ⊤ r) hu
  change e₀.hom.app ⊤ r = b.app ⊤ ((O.globalSectionsSmul (u : Γ(X,⊤))).app ⊤ r) at hc
  have hs : (show Γ(X,⊤) from (O.globalSectionsSmul (u : Γ(X,⊤))).app ⊤ r) =
      (u : Γ(X,⊤)) * r := globalSectionsSmul_app_top_apply O (u : Γ(X,⊤)) r
  have hv : g.hom.app ⊤ z = E.symm ((u : Γ(X,⊤)) * r) :=
    hg.symm.trans (hc.trans ((congrArg (fun a : Γ(X,⊤) => b.app ⊤ a) hs).trans (hb _)))
  exact (congrArg E hv).trans (E.apply_symm_apply _)

theorem actual_original_selected_direction_unweighted_canonical_readback
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k)
    (a : actualReesIndex (center p))
    (e : Cut (center p) a s ≃+* NativeSelectedCutRing (p j) i s)
    (hCoe : ∀ f : R k, e (coefficient (center p) a s f) =
      nativeSelectedCutBaseCoeff (p j) i s f) (d : ℕ) :
    let T := NativeSelectedCutRing (p j) i s
    let S := Spec (CommRingCat.of T)
    let v := originalGlobalSelectedDirectionPivot p j i s a e
    let β := (originalFiniteProjectiveCenter p).blowupToBase
    let D := Proj.twistingSheaf (planeGrading k) (d : ℤ)
    let Q := (pullback β).obj D
    ∀ eQ : (pullback v).obj Q ≅ SheafOfModules.unit S.ringCatSheaf,
      ∃ u : Tˣ, ∀ F : planeGrading k d,
        (Scheme.ΓSpecIso (CommRingCat.of T)).hom
          (show Γ(S,⊤) from eQ.hom.app ⊤
            (((pullbackPushforwardAdjunction v).unit.app Q).app ⊤
              (((pullbackPushforwardAdjunction β).unit.app D).app ⊤
                (Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ F)))) =
          (u : T) * nativeSelectedCutBaseCoeff (p j) i s
              (TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val) := by
  intro T S v β D Q eQ
  let c := nativeSelectedCutBaseCoeff (p j) i s
  let f := Spec.map (CommRingCat.ofHom c) ≫ xZeroParameterization k
  have hParam : parameterization k = xZeroParameterization k := by
    unfold parameterization affineToAway xZeroParameterization
    rw [actual_original_XZero_chart_coefficient_map]
  have hv : v ≫ β = f :=
    (actual_original_global_selected_direction_pivot_over_plane p j i s a e hCoe).trans
      (congrArg (fun q : affinePlane k ⟶ originalPlane k =>
        Spec.map (CommRingCat.ofHom c) ≫ q) hParam)
  let G : (pullback v).obj Q ≅ (pullback f).obj D :=
    (pullbackComp v β).app D ≪≫ (pullbackCongr hv).app D
  obtain ⟨E,hE⟩ := actual_original_XZero_pulled_top_frame k d f
    (actual_XZero_affine_preimage_top k c)
  obtain ⟨w,hw⟩ := actual_native_top_ring_frame_compare_linear_iso eQ G E
  let g := Scheme.ΓSpecIso (CommRingCat.of T)
  let u : Tˣ := Units.map g.hom.hom.toMonoidHom w⁻¹
  refine ⟨u,?_⟩
  intro F
  let z₀ := Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ F
  let z : Γ((pullback v).obj Q,⊤) :=
    ((pullbackPushforwardAdjunction v).unit.app Q).app ⊤
      (((pullbackPushforwardAdjunction β).unit.app D).app ⊤ z₀)
  let z' : Γ((pullback f).obj D,⊤) := ((pullbackPushforwardAdjunction f).unit.app D).app ⊤ z₀
  have hG : G.hom.app ⊤ z = z' := by
    change ((pullbackCongr hv).hom.app D).app ⊤
      (((pullbackComp v β).hom.app D).app ⊤ z) = _
    have h := actual_native_pullback_top_unit_comp β v D z₀
    change ((pullbackComp v β).hom.app D).app ⊤ z =
      ((pullbackPushforwardAdjunction (v ≫ β)).unit.app D).app ⊤ z₀ at h
    rw [h]
    exact actual_native_pullback_top_unit_congr hv D z₀
  let b : T := c (TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val)
  have hRead : E (G.hom.app ⊤ z) = g.inv b :=
    (congrArg E hG).trans ((hE F).trans (actual_XZero_affine_jet_coefficient k c F))
  let r : Γ(S,⊤) := eQ.hom.app ⊤ z
  have hMul : (w : Γ(S,⊤)) * r = g.inv b := (hw z).symm.trans hRead
  have hR : r = (↑w⁻¹ : Γ(S,⊤)) * g.inv b := by
    calc
      r = (↑w⁻¹ : Γ(S,⊤)) * ((w : Γ(S,⊤)) * r) := by
        rw [← mul_assoc,Units.inv_mul,one_mul]
      _ = _ := congrArg (fun y : Γ(S,⊤) => (↑w⁻¹ : Γ(S,⊤))*y) hMul
  have hB : g.hom (g.inv b) = b := g.inv_hom_id_apply b
  change g.hom r = (u : T) * b
  have hz := congrArg g.hom.hom hR
  rw [map_mul,hB] at hz
  exact hz

end
end BiranII.OriginalMovingDirectionCanonicalUnweightedReadback
