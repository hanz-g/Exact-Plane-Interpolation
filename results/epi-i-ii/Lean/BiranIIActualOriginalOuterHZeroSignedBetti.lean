import BiranIIActualOriginalOuterCornersHZero
import BiranIIOriginalFiniteTwoStageWeightedSignedClass
import BiranIINativeOfficialOrdinaryMarkedSignedSections
import EPIPaperICommonNefBetti

/-! Read the actual original fixed outer section rank as the zeroth
Betti number of the literal original signed two-stage marked class.
No combined plane or mark reindexing is needed for this leaf. It
is independent of the later disjoint outer Picard transport. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.GeometricNef
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.JointGluing
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open BiranII.OriginalFiniteTwoStageWeightedSignedClass
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeOfficialOrdinaryMarkedSignedSections
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance 2100] Field.toCommRing
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_outer_hZero_signed_betti
    {k : Type u} [Field k] [CharZero k]
    {A B : Type u} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → k × k) (hp : Function.Injective p) :
    let I := originalFiniteProjectiveCenter p
    let Y := I.blowup
    let π := originalGlobalFirstGround p
    ∀ (q : B → (Spec (.of k) ⟶ Y))
      (_hq : ∀ j, q j ≫ π = 𝟙 (Spec (.of k)))
      (_hqInj : Function.Injective (fun j => q j (⊥ : PrimeSpectrum k)))
      (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap
        I.blowupToBase).IsEffectiveCartier),
      let L : Y.IdealSheafData := ⨅ j, (q j).ker
      let X := L.blowup
      let _ : X.Over (Spec (.of k)) := ⟨L.blowupToBase ≫ π⟩
      ∀ (hCart₂ : ∀ j, ((q j).ker.comap L.blowupToBase).IsEffectiveCartier)
        (d : ℕ) (a : A → ℕ) (b : B → ℕ),
        outerOnY π q (originalFiniteProjectiveWeightedLine p a (d : ℤ)) b ∅ =
          (betti k (originalFiniteTwoStageSignedClass p q hCart₁ hCart₂ (d : ℤ)
            (fun i => (a i : ℤ)) (fun j => (b j : ℤ))) 0 : ℤ) := by
  classical
  intro I Y π q hq hqInj hCart₁ L X ovX hCart₂ d a b
  let β := L.blowupToBase
  let _ : Y.Over (Spec (.of k)) := ⟨π⟩
  let _ : X.Over (Spec (.of k)) := ovX
  have hGeom := actual_original_finite_first_geometry p hp
  let _ : IsProper π := hGeom.2.1
  let _ : SmoothOfRelativeDimension 2 π := hGeom.2.2
  let _ : IsSeparated π := inferInstance
  let Q := originalFiniteProjectiveWeightedLine p a (d : ℤ)
  have hQ := actual_original_finite_projective_weighted_line_frames_and_finite p hp a (d : ℤ)
  let D : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ.1⟩
  let v : B → ℤ := fun j => (b j : ℤ)
  obtain ⟨_hCart₂',⟨M,hM,_hFr⟩,hEq⟩ :=
    actual_native_official_ordinary_marked_signed_sections π q hq hqInj Q hQ.1
      v (by intro j; dsimp [v]; omega)
  obtain ⟨g⟩ := hEq M hM
  have hMClass : mk M =
      originalFiniteTwoStageSignedClass p q hCart₁ hCart₂ (d : ℤ)
        (fun i => (a i : ℤ)) v :=
    hM.trans (actual_original_finite_two_stage_weighted_signed_class p hp q a d v
      (actual_native_cofinal_line_isInvertible Q hQ.1) hCart₁ hCart₂)
  let K : Y.IdealSheafData := ∏ j, (q j).ker ^ b j
  let U := siteTensor ((Scheme.Modules.pullback β).obj Q) (K.comap β).sheaf
  have hRank : Module.finrank k Γ(M.obj,⊤) = Module.finrank k Γ(U,⊤) := by
    simpa only [U,K,v,Int.toNat_natCast] using g.finrank_eq
  have hOut : (Module.finrank k Γ(U,⊤) : ℤ) = outerOnY π q Q b ∅ := by
    let K' : Y.IdealSheafData := ∏ j, (q j).ker ^ (b j + if j ∈ (∅ : Finset B) then 1 else 0)
    have hK' : K' = K := by
      dsimp only [K',K]
      apply Finset.prod_congr rfl
      intro j _
      have hj : j ∉ (∅ : Finset B) := Finset.notMem_empty j
      rw [ite_eq_right hj,add_zero]
    have h : (Module.finrank k Γ(siteTensor ((Scheme.Modules.pullback β).obj Q)
        (K'.comap β).sheaf,⊤) : ℤ) = outerOnY π q Q b ∅ :=
      (actual_original_outer_all_corner_hZero π q hq hqInj D b hQ.2 ∅).2
    have hEq := congrArg (fun J : Y.IdealSheafData =>
      (Module.finrank k Γ(siteTensor ((Scheme.Modules.pullback β).obj Q)
        (J.comap β).sheaf,⊤) : ℤ)) hK'
    exact hEq.symm.trans h
  have hDim : Module.finrank k Γ(M.obj,⊤) =
      betti k (originalFiniteTwoStageSignedClass p q hCart₁ hCart₂ (d : ℤ)
        (fun i => (a i : ℤ)) v) 0 :=
    (betti_zero k M).symm.trans (congrArg (fun C : LineBundleClass X => betti k C 0) hMClass)
  exact hOut.symm.trans (congrArg (fun z : ℕ => (z : ℤ)) (hRank.symm.trans hDim))

end
end BiranII.JointOrdinary
