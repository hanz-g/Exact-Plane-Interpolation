import BiranIINativeActualClosedJetEvaluation
import BiranIISelectedOriginalPlaneFatPointQuotient
import BiranIIOriginalTauFirstPositiveTwisting
import BiranIIOriginalTauRatioGraphPowers

/-! The actual selected E_i and its true same original marked point,
with the registered affine coordinates, gives exactly the original
polynomial fat-point jet value at that q. The chosen eQ is fixed
outside the marked-site index and therefore shared by the roster. -/
namespace BiranII.SelectedOriginalPlaneJetSite
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeActualClosedJetEvaluation BiranII.NativeActualPlaneHomogeneousSource
open BiranII.SelectedOriginalPlaneFatPointQuotient BiranII.NativeClosedLineDiagram
open BiranII.OriginalTauFirstPlaneLabels BiranII.OriginalTauFirstPositiveTwisting
open BiranII.OriginalTauRatioGraphPowers EPIOneMarkedRees
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProjectiveFormsFatPointJets
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_mark_eval_kernel
    (k : Type u) [Field k] (p : k × k) :
    RingHom.ker (MvPolynomial.eval (markCoordinate p)) = markedIdeal p :=
  ratio_graph_eval_kernel k (markCoordinate p)

theorem actual_selected_original_tau_first_line_iso
    (k : Type u) [Field k] (d : ℕ) {E : Scheme.{u}}
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) :
    let L := Proj.twistingSheaf (planeGrading k) (d : ℤ)
    let Q := (pullback w).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (d : ℤ))
    Nonempty ((pullback (w ≫ (tauFirstPlaneIso k).hom)).obj L ≅ Q) := by
  intro L Q
  obtain ⟨eT,_hT⟩ := actual_original_tau_first_positive_twisting_rename k d
  exact ⟨((pullbackComp w (tauFirstPlaneIso k).hom).app L).symm ≪≫ (pullback w).mapIso eT⟩

theorem actual_selected_original_plane_jet_site
    (k : Type u) [Field k] (D : ℕ) {E : Scheme.{u}} [E.Over (Spec (CommRingCat.of k))]
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) [IsIso w]
    (hGround : w ≫ Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) =
      CategoryTheory.over E (Spec (CommRingCat.of k)))
    (m : Spec (CommRingCat.of k) ⟶ E) [IsClosedImmersion m]
    (p : k × k) (n : ℕ)
    (hm : m ≫ (w ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate p))) ≫ xZeroParameterization k) :
    let a := w ≫ (tauFirstPlaneIso k).hom
    let _ : IsIso a := by dsimp only [a]; infer_instance
    let ha : a ≫ Proj.toSpecCoeff (R := k) (planeGrading k) =
      CategoryTheory.over E (Spec (CommRingCat.of k)) := by
        change (w ≫ (tauFirstPlaneIso k).hom) ≫
          Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Fin 3) k) =
            CategoryTheory.over E (Spec (CommRingCat.of k))
        rw [Category.assoc,tau_first_plane_iso_over_ground,hGround]
    let L := Proj.twistingSheaf (planeGrading k) (D : ℤ)
    let Q := (pullback w).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ))
    let J := m.ker ^ n
    ∀ eQ : (pullback a).obj L ≅ Q,
    ∃ e : Γ(nativePushPullLine J.subschemeι Q,⊤) ≃ₗ[k]
        (MvPolynomial (Fin 2) k ⧸ markedIdeal p ^ n),
      ∀ F : planeGrading k D,
        e ((nativePushPullLineUnit J.subschemeι Q).app ⊤
          (nativeActualPlaneHomogeneousSource k D a ha Q eQ F)) =
        Ideal.Quotient.mk (markedIdeal p ^ n)
          (TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val) := by
  intro a hIso ha L Q J eQ
  let _ : IsIso a := hIso
  let C := MvPolynomial (Fin 2) k ⧸ markedIdeal p ^ n
  let q := Ideal.Quotient.mkₐ k (markedIdeal p ^ n)
  have hFat : ∃ b : Spec (CommRingCat.of C) ≅ J.subscheme,
      b.hom ≫ J.subschemeι ≫ a = Spec.map (CommRingCat.ofHom q.toRingHom) ≫ xZeroParameterization k := by
    let L₀ := RingHom.ker (MvPolynomial.eval (markCoordinate p))
    let P₀ (K : Ideal (MvPolynomial (Fin 2) k)) : Prop :=
      ∃ b : Spec (CommRingCat.of (MvPolynomial (Fin 2) k ⧸ K ^ n)) ≅ J.subscheme,
        b.hom ≫ J.subschemeι ≫ a =
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (K ^ n))) ≫ xZeroParameterization k
    have hL : L₀ = markedIdeal p := actual_original_mark_eval_kernel k p
    have h₀ : P₀ L₀ :=
      actual_selected_original_plane_fat_point_quotient k w m (markCoordinate p) n hm
    exact (congrArg P₀ hL).mp h₀
  obtain ⟨b,hb⟩ := hFat
  exact actual_native_closed_jet_evaluation_ground k C D a ha Q eQ J.subschemeι b q hb

end
end BiranII.SelectedOriginalPlaneJetSite
