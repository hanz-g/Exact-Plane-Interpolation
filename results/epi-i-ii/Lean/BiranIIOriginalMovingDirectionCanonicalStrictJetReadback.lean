import BiranIIOriginalMovingDirectionCanonicalUnweightedReadback
import BiranIINativeOriginalDirectionGlobalWeightedSection
import BiranIINativeGlobalAffineFrameMarkedEvaluation

/-! The actual same selected near point, on the original finite first
blowup. The actual first weighted section's image is a specified
original homogeneous section, not an arbitrary polynomial roster.
Use the already verified radial factor, canonical homogeneous
readout, and literal native fat quotient. -/
namespace BiranII.OriginalMovingDirectionCanonicalStrictJetReadback
open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.IdealSheafData
open EPIOneMarkedRees EPIOneMarkedRees.Overlap.Fractions EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Incidence.Coble.PlaneBlowup
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.CriticalProjectiveX0WeightFrame
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalWeightedRadialFactor
open BiranII.OriginalMovingDirectionCanonicalUnweightedReadback
open BiranII.NativeOriginalDirectionGlobalWeightedSection
open BiranII.NativeOriginalFirstDirectionStrictQuotient BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeGlobalAffineFrameMarkedEvaluation BiranII.NativeClosedLineDiagram
open BiranII.NativeIdealLineMultiplication BiranII.NativePullbackTopUnitNaturality
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_selected_direction_canonical_strict_jet_readback
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k) (hs : s ≠ 0)
    (hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (hOther : ∀ b : ι, b ≠ j → s ∈ markedIdeal (p b))
    (a : actualReesIndex (center p))
    (e : Cut (center p) a s ≃+* NativeSelectedCutRing (p j) i s)
    (hCoe : ∀ f : R k, e (coefficient (center p) a s f) =
      nativeSelectedCutBaseCoeff (p j) i s f) (nV : ι → ℕ) (d : ℕ) :
    let β := (originalFiniteProjectiveCenter p).blowupToBase
    let H := originalFiniteProjectiveExceptionalWeight p nV
    let D := Proj.twistingSheaf (planeGrading k) (d : ℤ)
    let Q := (pullback β).obj D
    let L := originalFiniteProjectiveWeightedLine p nV d
    ∀ (F : planeGrading k d) (σ : Γ(L,⊤)),
      let f : R k := TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val
      f ∈ markedIdeal (p j)^nV j →
      (nativeIdealLineMultiplication H Q).app ⊤ σ =
          ((pullbackPushforwardAdjunction β).unit.app D).app ⊤
            (Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ F) →
      ∀ (t : k) (m : ℕ),
        let q := originalGlobalSelectedDirectionMark p j i s a e hKeep t
        (nativePushPullLineUnit (q.ker^m).subschemeι L).app ⊤ σ = 0 ↔
          EPI.Incidence.Coble.PlaneBlowup.strict (p j) i (nV j) f ∈ markedIdeal (0,t)^m := by
  intro β H D Q L F σ f hOrder hGlobal
  let T := NativeSelectedCutRing (p j) i s
  let S := Spec (CommRingCat.of T)
  let v := originalGlobalSelectedDirectionPivot p j i s a e
  let B := (originalFiniteProjectiveCenter p).blowup
  let _ : B.Over (Spec (CommRingCat.of k)) := ⟨originalGlobalFirstGround p⟩
  let _ : IsOpenImmersion v := actual_original_global_selected_direction_pivot_open p j i s a e
  let _ : Algebra k T := (originalGlobalSelectedDirectionGroundCoeff p j i s).toAlgebra
  have hv : v ≫ (B ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k T)) :=
    actual_original_global_selected_direction_pivot_over_ground p j i s a e hCoe
  obtain ⟨eQ,eL,u,hRad⟩ := actual_original_global_selected_direction_weighted_radial_factor
    p j i s hs hOther a e hCoe nV (d : ℤ)
  obtain ⟨w,hCan⟩ := actual_original_selected_direction_unweighted_canonical_readback
    p j i s a e hCoe d eQ
  let c := nativeSelectedCutBaseCoeff (p j) i s
  let R₀ : T := (nativeSelectedCutRadius (p j) i s)^nV j
  let g := localizedDirectionCoefficient (p j) i (nativeCoeff (p j) i s)
  let y₀ := originalDirectionWeightedCoefficient (p j) i (nV j) f hOrder
  let y : T := g y₀
  let E := Scheme.ΓSpecIso (CommRingCat.of T)
  let μ := nativeIdealLineMultiplication H Q
  let z := ((pullbackPushforwardAdjunction v).unit.app L).app ⊤ σ
  let b : T := E.hom (show Γ(S,⊤) from eL.hom.app ⊤ z)
  have hClear : R₀ * y = c f := by
    have h := congrArg g
      (actual_original_direction_weighted_coefficient_radial k (p j) i (nV j) f hOrder)
    have hPow : g ((radial (p j) i)^nV j) = R₀ :=
      map_pow g (radial (p j) i) (nV j)
    have hProd : g ((radial (p j) i)^nV j * y₀) = R₀ * y :=
      (map_mul g _ _).trans (congrArg (fun a : T => a * y) hPow)
    exact hProd.symm.trans h
  have hNat := actual_native_pullback_top_unit_naturality v μ σ
  have hEq : ((pullback v).map μ).app ⊤ z =
      ((pullbackPushforwardAdjunction v).unit.app Q).app ⊤
        (((pullbackPushforwardAdjunction β).unit.app D).app ⊤
          (Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ F)) :=
    hNat.trans (congrArg (fun a : Γ(Q,⊤) =>
      ((pullbackPushforwardAdjunction v).unit.app Q).app ⊤ a) hGlobal)
  have hQ : E.hom (show Γ(S,⊤) from eQ.hom.app ⊤ (((pullback v).map μ).app ⊤ z)) =
      (w : T) * c f :=
    (congrArg (fun a : Γ((pullback v).obj Q,⊤) =>
      E.hom (show Γ(S,⊤) from eQ.hom.app ⊤ a)) hEq).trans (hCan F)
  have hMul : R₀ * ((u : T) * b) = R₀ * ((w : T) * y) := by
    calc
      _ = (R₀ * (u : T)) * b := (mul_assoc _ _ _).symm
      _ = (w : T) * c f := (hRad z).symm.trans hQ
      _ = (w : T) * (R₀ * y) := congrArg (fun a : T => (w : T) * a) hClear.symm
      _ = _ := mul_left_comm _ _ _
  let _ : IsDomain T := actual_native_selected_cut_domain (p j) i s hs
  have hR : R₀ ≠ 0 := pow_ne_zero _ (actual_native_selected_cut_radius_nonzero (p j) i s hs)
  have hB : (u : T) * b = (w : T) * y := mul_left_cancel₀ hR hMul
  let ξ : Tˣ := u⁻¹ * w
  have hb : b = (ξ : T) * y := by
    calc
      b = (↑u⁻¹ : T) * ((u : T) * b) := by rw [← mul_assoc,Units.inv_mul,one_mul]
      _ = (↑u⁻¹ : T) * ((w : T) * y) := congrArg (fun a : T => (↑u⁻¹ : T) * a) hB
      _ = _ := (mul_assoc _ _ _).symm
  intro t m q
  let ρ := originalGlobalSelectedDirectionEval p j i s hKeep t
  let r : T →ₐ[k] k := {
    toRingHom := ρ
    commutes' a := actual_original_global_selected_direction_eval_ground p j i s hKeep t a }
  let _ : IsClosedImmersion q :=
    actual_original_global_selected_direction_mark_closed p j i s a e hCoe hKeep t
  have hq : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ v = q := rfl
  obtain ⟨G,hG⟩ := actual_native_global_affine_frame_marked_evaluation k T v hv L eL q r hq m
  let J := Ideal.Quotient.mk ((RingHom.ker ρ)^m)
  let η := nativePushPullLineUnit (q.ker^m).subschemeι L
  have hValue : G (η.app ⊤ σ) = J ((ξ : T) * y) :=
    (hG σ).trans (congrArg J
      ((actual_native_global_affine_frame_coefficient_apply k T v hv L eL σ).trans hb))
  have hNull : η.app ⊤ σ = 0 ↔ J ((ξ : T) * y) = 0 :=
    ⟨fun h => hValue.symm.trans ((congrArg G h).trans (map_zero G)),
      fun h => G.injective ((hValue.trans h).trans (map_zero G).symm)⟩
  have hUnit : IsUnit (J (ξ : T)) := ξ.isUnit.map J
  have hQuot : J ((ξ : T) * y) = 0 ↔ J y = 0 := by
    rw [map_mul]
    exact hUnit.mul_right_eq_zero
  have hLocal : J y = 0 ↔ directionJetZero (p j) i t m y₀ :=
    actual_localized_direction_thick_jet_iff (p j) i (nativeCoeff (p j) i s) t m
      (BiranII.NativeOriginalMovingDirectionPrincipalRoster.actual_direction_base_separator_nonzero
        (p j) i s hKeep t) y₀
  exact hNull.trans (hQuot.trans (hLocal.trans
    (actual_original_direction_global_section_strict_jet k (p j) i t (nV j) m f hOrder)))

end
end BiranII.OriginalMovingDirectionCanonicalStrictJetReadback
