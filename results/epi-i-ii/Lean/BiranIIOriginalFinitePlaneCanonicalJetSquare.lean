import BiranIIOriginalFinitePlaneJetSquare
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-! The original finite marked Fin3 Hasse square with its SOURCE FIXED
to the actual homogeneous sections of O(D). A jet-square witness
with an unspecified source isomorphism cannot be used to compare
the strict-transform near-direction polynomial. This proof uses
the actual identity pullback adjunction and the same original
closed thick mark, not a rank or a second marking. -/
namespace BiranII.OriginalFinitePlaneCanonicalJetSquare
open AlgebraicGeometry CategoryTheory Scheme.Modules
open BiranII.OriginalFinitePlaneJetSquare BiranII.NativeActualClosedJetEvaluation
open BiranII.NativeMarkedFatPointAffineQuotient BiranII.NativeActualPlaneHomogeneousSource
open BiranII.OriginalSelectedPlaneHomogeneousSections BiranII.SelectedOriginalPlaneJetSite
open BiranII.NativeClosedLineDiagram BiranII.NativeWeightedLineKernel
open BiranII.FullRosterJetCokernel BiranII
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIOneMarkedRees EPI.PolynomialJet
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem actual_identity_pullback_top_readback
    {P : Scheme.{u}} (M : P.Modules) (s : Γ(M,⊤)) :
    ((Scheme.Modules.pullbackId P).hom.app M).app ⊤
      (((pullbackPushforwardAdjunction (𝟙 P)).unit.app M).app ⊤ s) = s := by
  let e := (Scheme.Modules.pullbackId P).app M
  have hc := unit_comp_pushforwardCongr_hom_app_pushforwardId_hom_app
    (e := 𝟙 P) rfl M
  have hv := congrArg (fun f : M ⟶ (Scheme.Modules.pullback (𝟙 P)).obj M =>
    f.app ⊤ s) hc
  have h : ((pullbackPushforwardAdjunction (𝟙 P)).unit.app M).app ⊤ s =
      e.inv.app ⊤ s := by
    have hv' : (((pullbackPushforwardAdjunction (𝟙 P)).unit.app M).app ⊤ ≫
        𝟙 Γ((pullback (𝟙 P)).obj M,⊤)) s =
          ((Scheme.Modules.pullbackId P).inv.app M).app ⊤ s := by
      simpa [Scheme.Modules.pullbackCongr] using hv
    let Q := (pullback (𝟙 P)).obj M
    let t : Γ(M,⊤) ⟶ Γ(Q,⊤) := ((pullbackPushforwardAdjunction (𝟙 P)).unit.app M).app ⊤
    have ht : (t ≫ 𝟙 Γ(Q,⊤)) s = t s :=
      congrArg (fun f : Γ(M,⊤) ⟶ Γ(Q,⊤) => f s) (Category.comp_id t)
    have hvTyped : (t ≫ 𝟙 Γ(Q,⊤)) s =
        ((Scheme.Modules.pullbackId P).inv.app M).app ⊤ s := hv'
    exact ht.symm.trans hvTyped
  change e.hom.app ⊤ (((pullbackPushforwardAdjunction (𝟙 P)).unit.app M).app ⊤ s) = s
  rw [h]
  exact congrArg (fun f : M ⟶ M => f.app ⊤ s) e.inv_hom_id


theorem actual_original_canonical_plane_fat_evaluation
    (k : Type u) [Field k] (D : ℕ) (p : k × k) (n : ℕ) :
    let P := Proj (planeGrading k)
    let _ : P.Over (Spec (CommRingCat.of k)) :=
      ⟨Proj.toSpecCoeff (R := k) (planeGrading k)⟩
    let L := Proj.twistingSheaf (planeGrading k) (D : ℤ)
    let m : Spec (CommRingCat.of k) ⟶ P := originalPointX₀ p.1 p.2
    let J := m.ker ^ n
    ∃ E : Γ(nativePushPullLine J.subschemeι L,⊤) ≃ₗ[k]
        (MvPolynomial (Fin 2) k ⧸ markedIdeal p ^ n),
      ∀ F : planeGrading k D,
        E ((nativePushPullLineUnit J.subschemeι L).app ⊤
            (Proj.toTwistingSheaf (planeGrading k) (rfl : (D : ℤ) = D) ⊤ F)) =
          Ideal.Quotient.mk (markedIdeal p ^ n)
            (TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val) := by
  intro P overP L m J
  let _ : P.Over (Spec (CommRingCat.of k)) := overP
  let _ : IsClosedImmersion m := originalPointX₀_isClosedImmersion p.1 p.2
  let _ : IsOpenImmersion (xZeroParameterization k) := xZeroParameterization_isOpenImmersion k
  let A := MvPolynomial (Fin 2) k
  let φ := CommRingCat.ofHom (MvPolynomial.eval (markCoordinate p))
  have hm : Spec.map φ ≫ xZeroParameterization k = m :=
    (actual_original_pointXZero_eq_fin3_affine_mark k p).symm
  let hFat (K : Ideal A) : Prop :=
    ∃ b : Spec (CommRingCat.of (A ⧸ K ^ n)) ≅ J.subscheme,
      b.hom ≫ J.subschemeι =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (K ^ n))) ≫ xZeroParameterization k
  have h0 : hFat (RingHom.ker φ.hom) :=
    actual_native_marked_fat_point_affine_quotient φ m (xZeroParameterization k) hm n
  have hK : RingHom.ker φ.hom = markedIdeal p := actual_original_mark_eval_kernel k p
  obtain ⟨b,hb⟩ := (congrArg hFat hK).mp h0
  let C := A ⧸ markedIdeal p ^ n
  let q := Ideal.Quotient.mkₐ k (markedIdeal p ^ n)
  let a : P ⟶ P := 𝟙 P
  let _ : IsIso a := by dsimp only [a]; infer_instance
  have ha : a ≫ Proj.toSpecCoeff (R := k) (planeGrading k) =
      CategoryTheory.over P (Spec (CommRingCat.of k)) := Category.id_comp _
  let eQ : (pullback a).obj L ≅ L := (Scheme.Modules.pullbackId P).app L
  have hComp : b.hom ≫ (J.subschemeι ≫ a) =
      Spec.map (CommRingCat.ofHom q.toRingHom) ≫ xZeroParameterization k := by
    have hq : q.toRingHom = Ideal.Quotient.mk (markedIdeal p ^ n) := rfl
    rw [hq,show a = 𝟙 P from rfl,Category.comp_id]
    exact hb
  obtain ⟨E,hE⟩ := actual_native_closed_jet_evaluation_ground k C D a ha L eQ
    J.subschemeι b q hComp
  refine ⟨E,?_⟩
  intro F
  have hSrc : nativeActualPlaneHomogeneousSource k D a ha L eQ F =
      Proj.toTwistingSheaf (planeGrading k) (rfl : (D : ℤ) = D) ⊤ F := by
    rw [actual_native_plane_homogeneous_source_apply]
    exact actual_identity_pullback_top_readback L _
  exact (congrArg (fun s : Γ(L,⊤) =>
    E ((nativePushPullLineUnit J.subschemeι L).app ⊤ s)) hSrc).symm.trans (hE F)


theorem actual_original_finite_plane_canonical_jet_square
    (k : Type u) [Field k] (D : ℕ) {ι : Type v} [Fintype ι]
    (p : ι → k × k) (n : ι → ℕ) :
    let P := Proj (planeGrading k)
    let _ : P.Over (Spec (CommRingCat.of k)) :=
      ⟨Proj.toSpecCoeff (R := k) (planeGrading k)⟩
    let L := Proj.twistingSheaf (planeGrading k) (D : ℤ)
    let m (i : ι) : Spec (CommRingCat.of k) ⟶ P :=
      originalPointX₀ (p i).1 (p i).2
    let a := (formsOfJetCoefficients D).trans (actualOriginalFin3HomogeneousGroundSections k D)
    let T := nativeGroundWeightedTupleEval k Finset.univ (fun i => (m i).ker) n L
    ∃ b : (∀ j : (Finset.univ : Finset ι),
      Γ(nativePushPullLine (((m j.val).ker ^ n j.val).subschemeι) L,⊤))
        ≃ₗ[k] Targets k n,
      ∀ c : Lower k (D+1), b (T (a c)) = atSites n p (D+1) c := by
  classical
  intro P overP L m a T
  let _ : P.Over (Spec (CommRingCat.of k)) := overP
  let nn (j : (Finset.univ : Finset ι)) := n j.val
  let pp (j : (Finset.univ : Finset ι)) := p j.val
  let eM := actualOriginalFin3HomogeneousGroundSections k D
  have hSites (j : (Finset.univ : Finset ι)) :
      ∃ e : Γ(nativePushPullLine (((m j.val).ker ^ n j.val).subschemeι) L,⊤)
          ≃ₗ[k] (MvPolynomial (Fin 2) k ⧸ markedIdeal (pp j) ^ nn j),
        ∀ F : planeGrading k D,
          e ((nativePushPullLineUnit (((m j.val).ker ^ n j.val).subschemeι) L).app ⊤
            (eM F)) = Ideal.Quotient.mk (markedIdeal (pp j) ^ nn j)
              (TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val) :=
    actual_original_canonical_plane_fat_evaluation k D (pp j) (nn j)
  choose eSite heSite using hSites
  let eValues := LinearEquiv.piCongrRight eSite
  have hSquare (F : planeGrading k D) :
      eValues (T (eM F)) = originalFatPointValues nn pp D F := by
    funext j
    exact (heSite j F).trans (originalFatPointValues_literal nn pp D F j).symm
  refine ⟨eValues.trans ((localJet nn pp).trans (fullRosterJetTargetsEquiv k n)),?_⟩
  intro c
  change fullRosterJetTargetsEquiv k n (localJet nn pp
    (eValues (T (eM (formsOfJetCoefficients D c))))) = _
  rw [hSquare,original_fat_point_jet_square]
  exact actual_full_roster_jet_target_square k n p (D+1) c

end
end BiranII.OriginalFinitePlaneCanonicalJetSquare
