import BiranIINativeFin3WeightedJetCokernel
import BiranIIFullRosterJetCokernel
import BiranIIOriginalFin3AffineRationalMarks
import EPIPaperIActualOriginalTenCenterProjectiveSupportCover

/-! One actual original Fin3 plane and the original finite affine
marking. The entire native closed thick evaluation tuple on its
literal O(D), not just its range dimension, is the ordered Hasse-jet
map under a single source isomorphism and one label-preserving target
isomorphism. No near-direction or rank assertion is made. -/
namespace BiranII.OriginalFinitePlaneJetSquare
open AlgebraicGeometry CategoryTheory Scheme.Modules
open HomogeneousLocalization
open BiranII.NativeFin3WeightedJetCokernel
open BiranII.OriginalTauFirstPlaneLabels BiranII.SelectedOriginalWeightedJetSquare
open BiranII.NativeClosedEvaluationModuleIso BiranII.NativeClosedLineDiagram
open BiranII.NativeIsoGroundGlobalSections BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeWeightedLineKernel BiranII.FullRosterJetCokernel
open BiranII.OriginalFin3AffineRationalMarks
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_XZero_chart_coefficient_map (k : Type u) [Field k] :
    EPIPaperI.ActualPlaneChartZero.dehomogenize k = xZeroDehom k := by
  have h : coordinateEvaluation k =
      (TauCeti.dehomogenize (R := k) (0 : Fin 3)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact (MvPolynomial.eval₂Hom_C _ _ c).trans (MvPolynomial.aeval_C _ c).symm
    · intro i
      rw [show coordinateEvaluation k (MvPolynomial.X i) =
        Fin.cases (1 : Poly₂ k) (fun j : Fin 2 => MvPolynomial.X j) i from
          MvPolynomial.eval₂Hom_X' _ _ i]
      have hX :
          (TauCeti.dehomogenize (R := k) (0 : Fin 3)).toRingHom (MvPolynomial.X i) =
            Fin.insertNth (α := fun _ => MvPolynomial (Fin 2) k)
              (0 : Fin 3) 1 MvPolynomial.X i := by
        change (TauCeti.dehomogenize (R := k) (0 : Fin 3)) (MvPolynomial.X i) =
          Fin.insertNth (α := fun _ => MvPolynomial (Fin 2) k)
            (0 : Fin 3) 1 MvPolynomial.X i
        exact TauCeti.dehomogenize_X (R := k) (0 : Fin 3) i
      rw [hX]
      fin_cases i <;> rfl
  unfold EPIPaperI.ActualPlaneChartZero.dehomogenize xZeroDehom
  refine Away.lift_eq_of_forall_mem
      (𝒜 := planeGrading k) _ _ (1 : (Poly₂ k)ˣ) ?_ (xZero_degree k) _ _
  intro n a _ha
  simp only [Units.val_one,one_pow,one_mul]
  exact DFunLike.congr_fun h a


theorem actual_original_pointXZero_eq_fin3_affine_mark
    (k : Type u) [Field k] (p : k × k) :
    originalPointX₀ p.1 p.2 = actualFin3AffineMark k p := by
  have hEval : (pointEval p.1 p.2).toRingHom =
      MvPolynomial.eval (markCoordinate p) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact (MvPolynomial.aeval_C _ c).trans (MvPolynomial.eval_C c).symm
    · intro i
      rw [show (pointEval p.1 p.2).toRingHom (MvPolynomial.X i) =
        (if i = 0 then p.1 else p.2) from MvPolynomial.aeval_X _ i,MvPolynomial.eval_X]
      fin_cases i <;> rfl
  unfold originalPointX₀ affineSpecAt parameterization affineToAway
    actualFin3AffineMark xZeroParameterization
  rw [hEval,actual_original_XZero_chart_coefficient_map]


theorem actual_original_finite_plane_jet_square
    (k : Type u) [Field k] (D : ℕ) {ι : Type v} [Fintype ι]
    (p : ι → k × k) (n : ι → ℕ) :
    let P := Proj (planeGrading k)
    let _ : P.Over (Spec (CommRingCat.of k)) :=
      ⟨Proj.toSpecCoeff (R := k) (planeGrading k)⟩
    let L := Proj.twistingSheaf (planeGrading k) (D : ℤ)
    let m (i : ι) : Spec (CommRingCat.of k) ⟶ P :=
      originalPointX₀ (p i).1 (p i).2
    let T := nativeGroundWeightedTupleEval k Finset.univ (fun i => (m i).ker) n L
    ∃ (eSource : Γ(L,⊤) ≃ₗ[k] BiranII.Lower k (D+1))
      (eTarget : (∀ a : (Finset.univ : Finset ι),
        Γ(nativePushPullLine (((m a.val).ker ^ n a.val).subschemeι) L,⊤))
          ≃ₗ[k] BiranII.Targets k n),
      ∀ x : Γ(L,⊤), eTarget (T x) = BiranII.atSites n p (D+1) (eSource x) := by
  classical
  intro P overP L m T
  let _ : P.Over (Spec (CommRingCat.of k)) := overP
  let H := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
  let w := (tauFirstPlaneIso k).inv
  let _ : IsIso w := by dsimp only [w]; infer_instance
  have ha : w ≫ (tauFirstPlaneIso k).hom = 𝟙 P := (tauFirstPlaneIso k).inv_hom_id
  have hGround : w ≫ Proj.toSpecCoeff (R := k) H =
      CategoryTheory.over P (Spec (CommRingCat.of k)) := by
    change (tauFirstPlaneIso k).inv ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) =
      Proj.toSpecCoeff (R := k) (planeGrading k)
    rw [← tau_first_plane_iso_over_ground k,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  have hm (a : ι) : m a ≫ (w ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (p a)))) ≫
        xZeroParameterization k := by
    rw [ha,Category.comp_id]
    exact actual_original_pointXZero_eq_fin3_affine_mark k (p a)
  have hc (a : ι) : IsClosedImmersion (m a) :=
    originalPointX₀_isClosedImmersion (p a).1 (p a).2
  let Q := (Scheme.Modules.pullback w).obj (Proj.twistingSheaf H (D : ℤ))
  obtain ⟨eL⟩ := actual_native_fin3_to_tau_first_pulled_twist_iso k D
  let e : L ≅ Q := eL
  let eSrc := nativeActualModuleIsoGroundSections k e
  let eT := LinearEquiv.piCongrRight (fun a : (Finset.univ : Finset ι) =>
    nativeActualModuleIsoGroundSections k
      (nativePushPullLineModuleIso (((m a.val).ker ^ n a.val).subschemeι) e))
  let TQ := nativeGroundWeightedTupleEval k Finset.univ (fun i => (m i).ker) n Q
  have hNat (x : Γ(L,⊤)) : eT (T x) = TQ (eSrc x) := by
    funext a
    exact actual_native_closed_evaluation_module_iso_square k
      (((m a.val).ker ^ n a.val).subschemeι) e x
  obtain ⟨a,b,h⟩ := actual_selected_original_weighted_jet_square k D w hGround
    (Finset.univ : Finset ι) m p n hc hm
  refine ⟨eSrc.trans a.symm,eT.trans (b.trans (fullRosterJetTargetsEquiv k n)),?_⟩
  intro x
  change fullRosterJetTargetsEquiv k n (b (eT (T x))) =
    BiranII.atSites n p (D+1) (a.symm (eSrc x))
  rw [hNat]
  have hSq := h (a.symm (eSrc x))
  rw [a.apply_symm_apply] at hSq
  rw [hSq]
  exact actual_full_roster_jet_target_square k n p (D+1) (a.symm (eSrc x))

end
end BiranII.OriginalFinitePlaneJetSquare
