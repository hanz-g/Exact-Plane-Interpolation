import BiranIINativeFixedMovingMarkedLineRank
import EPI.RankLocus

/-! The actual one-moving-direction line has H⁰ no larger at a
slope on a principal open containing the specified original t₀.
Use the previously checked native global restriction roster on
the same affine frame, not an abstract rank specialization or a
changed mark. This is the missing effective-class specialization
input for the original very-general moving-point argument. -/
namespace BiranII.NativeMovingDirectionSpecializationUpper
open AlgebraicGeometry CategoryTheory Scheme.Modules LinearMap
open EPIOneMarkedRees
open BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeGlobalSelectedDirectionSectionRank
open BiranII.NativeOriginalMovingDirectionNativeRoster
open BiranII.NativeFixedMovingMarkedLineRank
open BiranII.NativeWeightedLineKernel BiranII.NativeClosedLineDiagram
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeIdealLineMultiplication
open EPIPaperI.CriticalNativeUnitPullbackStructural
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPIShared.MarkedRankOpen
open scoped AlgebraicGeometry BigOperators Matrix
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {Y : Scheme.{u}}
  [Y.Over (Spec (CommRingCat.of k))]

/-- A principal open through the actual specified slope controls the
native section nullity on the SAME finite-dimensional section space. -/
theorem actual_native_global_selected_direction_subspace_specialization_upper
    [CharZero k] (p : k × k) (i : Fin 2) (s : R k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0)
    (v : Spec (CommRingCat.of (NativeRankChartRing p i s)) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (nativeRankChartGround p i s)))
    (M : Y.Modules)
    (e : (pullback v).obj M ≅ nativeUnit (Spec (CommRingCat.of (NativeRankChartRing p i s))))
    (V : Submodule k Γ(M,⊤)) [Module.Finite k V] (n : ℕ) (t₀ : k) :
    ∃ D : Polynomial k, D.eval t₀ ≠ 0 ∧
      ∀ t : k, D.eval t ≠ 0 →
        Module.finrank k (nativeActualSelectedDirectionSubspaceKernel p i s hs v M V n t) ≤
          Module.finrank k (nativeActualSelectedDirectionSubspaceKernel p i s hs v M V n t₀) := by
  classical
  let B := Module.finBasis k V
  let L := B.equivFun.symm
  let b (a : Fin (Module.finrank k V)) : Γ(M,⊤) := V.subtype (B a)
  have hComb : Fintype.linearCombination k b = V.subtype.comp L.toLinearMap := by
    apply LinearMap.ext
    intro x
    change Fintype.linearCombination k b x = V.subtype (B.equivFun.symm x)
    calc
      _ = ∑ a, x a • V.subtype (B a) := Fintype.linearCombination_apply k b x
      _ = ∑ a, V.subtype (x a • B a) :=
        Finset.sum_congr rfl (fun a _ => (map_smul V.subtype (x a) (B a)).symm)
      _ = V.subtype (∑ a, x a • B a) := (map_sum V.subtype _ _).symm
      _ = _ := congrArg V.subtype (Module.Basis.equivFun_symm_apply B x).symm
  have hDim (t : k) :
      Module.finrank k (nativeActualSelectedDirectionRosterKernel p i s hs v M b n t) =
      Module.finrank k (nativeActualSelectedDirectionSubspaceKernel p i s hs v M V n t) := by
    let Q := nativeActualSelectedDirectionSubspaceKernel p i s hs v M V n t
    have hKer : nativeActualSelectedDirectionRosterKernel p i s hs v M b n t =
        Q.comap L.toLinearMap := by
      change ker ((nativeActualSelectedDirectionRestrictionMap p i s hs v M n t).comp
        (Fintype.linearCombination k b)) = _
      rw [hComb,← LinearMap.comp_assoc,LinearMap.ker_comp]
    have hRange : Q ≤ LinearMap.range L.toLinearMap := by
      intro z _
      exact ⟨L.symm z,L.apply_symm_apply z⟩
    rw [hKer]
    exact (Submodule.comap_equiv_self_of_inj_of_le L.injective hRange).finrank_eq
  obtain ⟨y,hKer,_hConv⟩ :=
    actual_native_global_selected_direction_roster_kernel p i s hs v hv M e b
  let A := nativeChartMovingDirectionMatrix p i n y
  let r₀ := (A.map (Polynomial.evalRingHom t₀)).rank
  obtain ⟨rows,cols,hMinor⟩ :=
    (le_rank_iff_minor (r := r₀) A (Polynomial.evalRingHom t₀)).mp le_rfl
  let D := (A.submatrix rows cols).det
  refine ⟨D,hMinor,fun t ht => ?_⟩
  have hRank : (A.map (Polynomial.evalRingHom t₀)).rank ≤
      (A.map (Polynomial.evalRingHom t)).rank :=
    (le_rank_iff_minor (r := r₀) A (Polynomial.evalRingHom t)).mpr ⟨rows,cols,ht⟩
  have hNt := ((A.map (Polynomial.evalRingHom t)).mulVecLin).finrank_range_add_finrank_ker
  have hN₀ := ((A.map (Polynomial.evalRingHom t₀)).mulVecLin).finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_pi] at hNt hN₀
  rw [← hDim t,← hDim t₀,hKer n t,hKer n t₀]
  change Module.finrank k (ker (A.map (Polynomial.evalRingHom t)).mulVecLin) ≤
    Module.finrank k (ker (A.map (Polynomial.evalRingHom t₀)).mulVecLin)
  omega

variable {ι : Type w} [Fintype ι]

/-- Actual H⁰ of the original line with its fixed marks and ONE moving
mark, using the same physical selected chart. Both comparison points
retain their actual distinct supports. -/
theorem actual_native_fixed_moving_marked_line_specialization_upper
    [CharZero k] (p : k × k) (i : Fin 2) (s : R k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0)
    (v : Spec (CommRingCat.of (NativeRankChartRing p i s)) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (nativeRankChartGround p i s)))
    (M : Y.Modules) (hM : HasNativeCofinalFrames M) [Module.Finite k Γ(M,⊤)]
    (e : (pullback v).obj M ≅ nativeUnit (Spec (CommRingCat.of (NativeRankChartRing p i s))))
    (q : ι → (Spec (CommRingCat.of k) ⟶ Y)) (w : ι → ℕ)
    (n : ℕ) (t₀ : k)
    (hFixed : Pairwise (fun a b =>
      Disjoint (((q a).ker).support : Set ↥Y) (((q b).ker).support : Set ↥Y)))
    (hMove₀ : ∀ j, Disjoint
      ((nativeActualSelectedDirectionChartMark p i s hs v t₀).ker.support : Set ↥Y)
      (((q j).ker).support : Set ↥Y)) :
    ∃ D : Polynomial k, D.eval t₀ ≠ 0 ∧
      ∀ t : k, D.eval t ≠ 0 →
        (∀ j, Disjoint
          ((nativeActualSelectedDirectionChartMark p i s hs v t).ker.support : Set ↥Y)
          (((q j).ker).support : Set ↥Y)) →
        Module.finrank k Γ(nativeFixedMovingMarkedLine M q w
          (nativeActualSelectedDirectionChartMark p i s hs v t) n,⊤) ≤
        Module.finrank k Γ(nativeFixedMovingMarkedLine M q w
          (nativeActualSelectedDirectionChartMark p i s hs v t₀) n,⊤) := by
  let V := nativeFixedMarkedKernel M q w
  let _ : Module.Finite k V := inferInstance
  obtain ⟨D,hD,hR⟩ :=
    actual_native_global_selected_direction_subspace_specialization_upper p i s hs v hv M e V n t₀
  have hDim (t : k) (hm : ∀ j, Disjoint
      ((nativeActualSelectedDirectionChartMark p i s hs v t).ker.support : Set ↥Y)
      (((q j).ker).support : Set ↥Y)) :
      Module.finrank k Γ(nativeFixedMovingMarkedLine M q w
        (nativeActualSelectedDirectionChartMark p i s hs v t) n,⊤) =
      Module.finrank k (nativeActualSelectedDirectionSubspaceKernel p i s hs v M V n t) := by
    obtain ⟨E,_hE⟩ := actual_native_fixed_moving_marked_line_kernel M hM q w
      (nativeActualSelectedDirectionChartMark p i s hs v t) n hFixed hm
    exact E.finrank_eq
  refine ⟨D,hD,fun t ht hm => ?_⟩
  rw [hDim t hm,hDim t₀ hMove₀]
  exact hR t ht

end
end BiranII.NativeMovingDirectionSpecializationUpper
