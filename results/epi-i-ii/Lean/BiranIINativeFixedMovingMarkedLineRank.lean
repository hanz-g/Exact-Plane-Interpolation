import BiranIINativeGlobalSelectedDirectionSectionRank
import BiranIINativeWeightedLineKernel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-! The fixed AND moving original fat conditions on one actual global
module, with the two sets of labels preserved. First identify the
literal weighted ideal section space with the moving restriction
kernel on the fixed restriction kernel. Then exclude the finitely
many actual fixed points from the one chosen slope chart. The same
actual global-section rank theorem gives the adjacent-weight inequality
on the nonempty principal slope open. No second-blowup direct image
or unrestricted global maximum-rank assertion is made here. -/
namespace BiranII.NativeFixedMovingMarkedLineRank
open AlgebraicGeometry CategoryTheory Scheme.Modules LinearMap
open EPIOneMarkedRees
open BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeGlobalSelectedDirectionSectionRank
open BiranII.NativeWeightedLineKernel BiranII.NativeClosedLineDiagram
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeIdealLineMultiplication
open EPIPaperI.CriticalNativeUnitPullbackStructural
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {Y : Scheme.{u}}
  [Y.Over (Spec (CommRingCat.of k))] {ι : Type w} [Fintype ι]

abbrev nativeFixedMarkedKernel
    (M : Y.Modules) (q : ι → (Spec (CommRingCat.of k) ⟶ Y)) (w : ι → ℕ) :
    Submodule k Γ(M,⊤) :=
  ker (nativeGroundWeightedTupleEval k Finset.univ (fun j => (q j).ker) w M)

abbrev nativeFixedMovingMarkedIdeal
    (q : ι → (Spec (CommRingCat.of k) ⟶ Y)) (w : ι → ℕ)
    (m : Spec (CommRingCat.of k) ⟶ Y) (n : ℕ) : Y.IdealSheafData :=
  m.ker ^ n * ∏ j, (q j).ker ^ w j

abbrev nativeFixedMovingMarkedLine
    (M : Y.Modules) (q : ι → (Spec (CommRingCat.of k) ⟶ Y)) (w : ι → ℕ)
    (m : Spec (CommRingCat.of k) ⟶ Y) (n : ℕ) : Y.Modules :=
  siteTensor M (nativeFixedMovingMarkedIdeal q w m n).sheaf

abbrev nativeFixedMovingMarkedKernel
    (M : Y.Modules) (q : ι → (Spec (CommRingCat.of k) ⟶ Y)) (w : ι → ℕ)
    (m : Spec (CommRingCat.of k) ⟶ Y) (n : ℕ) :
    Submodule k (nativeFixedMarkedKernel M q w) :=
  ker ((nativeActualGroundSectionsMap k (nativePushPullLineUnit (m.ker^n).subschemeι M)).comp
    (nativeFixedMarkedKernel M q w).subtype)

/-- The actual Γ of the literal product ideal is the kernel of the
one moving restriction on the fixed tuple kernel. The value in the
original Γ(M) is precisely its native multiplication map. -/
theorem actual_native_fixed_moving_marked_line_kernel
    (M : Y.Modules) (hM : HasNativeCofinalFrames M)
    (q : ι → (Spec (CommRingCat.of k) ⟶ Y)) (w : ι → ℕ)
    (m : Spec (CommRingCat.of k) ⟶ Y) (n : ℕ)
    (hFixed : Pairwise (fun a b =>
      Disjoint (((q a).ker).support : Set ↥Y) (((q b).ker).support : Set ↥Y)))
    (hMove : ∀ a, Disjoint (m.ker.support : Set ↥Y) (((q a).ker).support : Set ↥Y)) :
    ∃ e : Γ(nativeFixedMovingMarkedLine M q w m n,⊤) ≃ₗ[k]
        nativeFixedMovingMarkedKernel M q w m n,
      ∀ x, (e x).val.val =
        (nativeIdealLineMultiplication (nativeFixedMovingMarkedIdeal q w m n) M).app ⊤ x := by
  let J : Option ι → Y.IdealSheafData := fun a => a.elim m.ker (fun j => (q j).ker)
  let W : Option ι → ℕ := fun a => a.elim n w
  let K := nativeFixedMovingMarkedIdeal q w m n
  have hK : K = ∏ a ∈ (Finset.univ : Finset (Option ι)), J a ^ W a := by
    change m.ker ^ n * (∏ j, (q j).ker ^ w j) = ∏ a : Option ι, J a ^ W a
    exact (Fintype.prod_option (fun a => J a ^ W a)).symm
  have hd : Pairwise (fun a b => Disjoint ((J a).support : Set ↥Y) ((J b).support : Set ↥Y)) := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some j => exact hMove j
    | some j =>
      cases b with
      | none => exact (hMove j).symm
      | some l => exact hFixed (fun h => hab (congrArg some h))
  obtain ⟨e0,h0⟩ := actual_native_finite_weighted_line_kernel
    k Finset.univ J W K hK hd M hM
  let V := nativeFixedMarkedKernel M q w
  let g := nativeActualGroundSectionsMap k (nativePushPullLineUnit (m.ker^n).subschemeι M)
  let T := nativeGroundWeightedTupleEval k Finset.univ J W M
  let Z := ker T
  let U := nativeFixedMovingMarkedKernel M q w m n
  have hMem (x : Γ(M,⊤)) : x ∈ Z ↔ x ∈ V ∧ g x = 0 := by
    constructor
    · intro h
      have hT := LinearMap.mem_ker.mp h
      constructor
      · apply LinearMap.mem_ker.mpr
        funext a
        exact congrFun hT (⟨some a.val,Finset.mem_univ _⟩ :
          (Finset.univ : Finset (Option ι)))
      · exact congrFun hT (⟨none,Finset.mem_univ _⟩ :
          (Finset.univ : Finset (Option ι)))
    · rintro ⟨hV,hg⟩
      apply LinearMap.mem_ker.mpr
      funext a
      rcases a with ⟨a,_⟩
      cases a with
      | none => exact hg
      | some j =>
        exact congrFun (LinearMap.mem_ker.mp hV) (⟨j,Finset.mem_univ j⟩ : (Finset.univ : Finset ι))
  let f : U →ₗ[k] Z := (V.subtype.comp U.subtype).codRestrict Z
    (fun x => (hMem x.val.val).mpr ⟨x.val.property,LinearMap.mem_ker.mp x.property⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : Z => z.val) h
    · intro z
      obtain ⟨hv,hg⟩ := (hMem z.val).mp z.property
      let x : V := ⟨z.val,hv⟩
      let y : U := ⟨x,LinearMap.mem_ker.mpr hg⟩
      exact ⟨y,Subtype.ext rfl⟩
  let E := LinearEquiv.ofBijective f hf
  refine ⟨e0.trans E.symm,?_⟩
  intro x
  exact (congrArg Subtype.val (E.apply_symm_apply (e0 x))).trans (h0 x)

omit [Y.Over (Spec (CommRingCat.of k))] in
private theorem disjoint_actual_mark_points
    (a b : Spec (CommRingCat.of k) ⟶ Y)
    [IsClosedImmersion a] [IsClosedImmersion b]
    (h : a (⊥ : PrimeSpectrum k) ≠ b (⊥ : PrimeSpectrum k)) :
    Disjoint (a.ker.support : Set ↥Y) (b.ker.support : Set ↥Y) := by
  let _ : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  rw [Scheme.Hom.support_ker,a.isClosedEmbedding.isClosed_range.closure_eq,
    Scheme.Hom.support_ker,b.isClosedEmbedding.isClosed_range.closure_eq,Set.disjoint_left]
  rintro x ⟨v,rfl⟩ ⟨z,hz⟩
  have hv : v = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
  have hz' : z = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
  exact h ((congrArg a hv).symm.trans (hz.symm.trans (congrArg b hz')))

/-- The literal original line with fixed other marks and the one moving
mark has finite sections and the adjacent-weight convexity inequality
on a nonempty principal slope open, with no collision on that open. -/
theorem actual_native_fixed_moving_marked_line_discrete_convex
    [CharZero k] (p : k × k) (i : Fin 2) (s : R k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0)
    (v : Spec (CommRingCat.of (NativeRankChartRing p i s)) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (nativeRankChartGround p i s)))
    (M : Y.Modules) (hM : HasNativeCofinalFrames M) [Module.Finite k Γ(M,⊤)]
    (e : (pullback v).obj M ≅ nativeUnit (Spec (CommRingCat.of (NativeRankChartRing p i s))))
    (q : ι → (Spec (CommRingCat.of k) ⟶ Y)) (w : ι → ℕ)
    (hClosed : ∀ j, IsClosedImmersion (q j))
    (hFixed : Function.Injective (fun j => q j (⊥ : PrimeSpectrum k)))
    (hMoveClosed : ∀ t : k, IsClosedImmersion (nativeActualSelectedDirectionChartMark p i s hs v t))
    (hMoveInj : Function.Injective (fun t : k =>
      nativeActualSelectedDirectionChartMark p i s hs v t (⊥ : PrimeSpectrum k)))
    (n : ℕ) :
    ∃ d : Polynomial k, d ≠ 0 ∧ (∃ t : k, d.eval t ≠ 0) ∧
      ∀ t : k, d.eval t ≠ 0 →
        let m := nativeActualSelectedDirectionChartMark p i s hs v t
        (∀ j, m (⊥ : PrimeSpectrum k) ≠ q j (⊥ : PrimeSpectrum k)) ∧
        (∀ r : ℕ, Module.Finite k Γ(nativeFixedMovingMarkedLine M q w m r,⊤)) ∧
        2 * Module.finrank k Γ(nativeFixedMovingMarkedLine M q w m (n+1),⊤) ≤
          Module.finrank k Γ(nativeFixedMovingMarkedLine M q w m n,⊤) +
          Module.finrank k Γ(nativeFixedMovingMarkedLine M q w m (n+2),⊤) + 1 := by
  classical
  let V := nativeFixedMarkedKernel M q w
  let _ : Module.Finite k V := inferInstance
  obtain ⟨D,hD,_hEx,hR⟩ := actual_native_global_selected_direction_subspace_convex p i s hs v hv M e V n
  let m := nativeActualSelectedDirectionChartMark p i s hs v
  let bad (j : ι) := if H : ∃ t : k, m t (⊥ : PrimeSpectrum k) = q j (⊥ : PrimeSpectrum k)
    then Classical.choose H else 0
  have hBad (j : ι) (t : k) (h : m t (⊥ : PrimeSpectrum k) = q j (⊥ : PrimeSpectrum k)) :
      t = bad j := by
    have hex : ∃ t : k, m t (⊥ : PrimeSpectrum k) = q j (⊥ : PrimeSpectrum k) := ⟨t,h⟩
    unfold bad
    rw [dite_eq_left hex]
    exact hMoveInj (h.trans (Classical.choose_spec hex).symm)
  let d := D * ∏ j, (Polynomial.X - Polynomial.C (bad j))
  have hd : d ≠ 0 := mul_ne_zero hD
    (Finset.prod_ne_zero_iff.mpr (fun j _ => Polynomial.X_sub_C_ne_zero (bad j)))
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  have hne : ∃ t : k, d.eval t ≠ 0 := by
    by_contra! h
    apply hd
    apply Polynomial.funext
    intro t
    rw [h t,Polynomial.eval_zero]
  refine ⟨d,hd,hne,?_⟩
  intro t ht
  have hDt : D.eval t ≠ 0 := by
    intro hz
    apply ht
    change (Polynomial.evalRingHom t) (D * ∏ j, (Polynomial.X - Polynomial.C (bad j))) = 0
    rw [map_mul]
    change D.eval t * _ = 0
    rw [hz,zero_mul]
  have hApart (j : ι) : m t (⊥ : PrimeSpectrum k) ≠ q j (⊥ : PrimeSpectrum k) := by
    intro h
    have hj := hBad j t h
    apply ht
    change (Polynomial.evalRingHom t) (D * ∏ j, (Polynomial.X - Polynomial.C (bad j))) = 0
    rw [map_mul,map_prod]
    have hz : (Polynomial.evalRingHom t) (Polynomial.X - Polynomial.C (bad j)) = 0 := by
      change (Polynomial.X - Polynomial.C (bad j)).eval t = 0
      rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,hj,sub_self]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) hz)
  have hsF : Pairwise (fun a b =>
      Disjoint (((q a).ker).support : Set ↥Y) (((q b).ker).support : Set ↥Y)) := by
    intro a b hab
    let _ : IsClosedImmersion (q a) := hClosed a
    let _ : IsClosedImmersion (q b) := hClosed b
    exact disjoint_actual_mark_points (q a) (q b) (fun h => hab (hFixed h))
  have hsM (j : ι) : Disjoint ((m t).ker.support : Set ↥Y) (((q j).ker).support : Set ↥Y) := by
    let _ : IsClosedImmersion (m t) := hMoveClosed t
    let _ : IsClosedImmersion (q j) := hClosed j
    exact disjoint_actual_mark_points (m t) (q j) (hApart j)
  let E (r : ℕ) := Classical.choose
    (actual_native_fixed_moving_marked_line_kernel M hM q w (m t) r hsF hsM)
  have hFin (r : ℕ) : Module.Finite k Γ(nativeFixedMovingMarkedLine M q w (m t) r,⊤) :=
    Module.Finite.equiv (E r).symm
  have hDim (r : ℕ) : Module.finrank k Γ(nativeFixedMovingMarkedLine M q w (m t) r,⊤) =
      Module.finrank k (nativeActualSelectedDirectionSubspaceKernel p i s hs v M V r t) :=
    (E r).finrank_eq
  refine ⟨hApart,hFin,?_⟩
  rw [hDim (n+1),hDim n,hDim (n+2)]
  exact hR t hDt

end
end BiranII.NativeFixedMovingMarkedLineRank
