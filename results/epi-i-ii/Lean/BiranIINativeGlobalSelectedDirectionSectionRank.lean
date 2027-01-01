import BiranIINativeGlobalAffineFrameMarkedEvaluation
import BiranIINativeOriginalMovingDirectionPrincipalRoster
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Actual global section kernel on one genuine fixed native chart.
The chart ground coefficient is the one in the already checked
localized rank roster. The SAME moving mark on the original scheme
is evaluated by the native closed fat subscheme, and the SAME finite
section roster is used for every order and slope. No claim of a
surjective evaluation or of a chosen abstract replacement module. -/
namespace BiranII.NativeGlobalSelectedDirectionSectionRank
open AlgebraicGeometry CategoryTheory Scheme.Modules LinearMap
open EPIOneMarkedRees
open BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeOriginalFirstDirectionStrictQuotient
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionPrincipalRoster
open BiranII.NativeOriginalMovingDirectionNativeRoster
open BiranII.NativeOriginalMovingDirectionNativeRosterRank
open BiranII.NativeGlobalAffineFrameMarkedEvaluation
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open EPIPaperI.CriticalNativeUnitPullbackStructural
open scoped AlgebraicGeometry BigOperators Matrix
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k]

abbrev NativeRankChartRing (p : k × k) (i : Fin 2) (s : R k) :=
  DirectionPrincipalChart p i (nativeCoeff p i s)

abbrev nativeRankChartGround (p : k × k) (i : Fin 2) (s : R k) :
    k →+* NativeRankChartRing p i s :=
  (localizedDirectionCoefficient p i (nativeCoeff p i s)).comp
    ((nativeCoeff p i).comp (MvPolynomial.C : k →+* R k))

abbrev nativeRankChartResidue (p : k × k) (i : Fin 2) (s : R k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0) (t : k) :
    NativeRankChartRing p i s →+* k :=
  localizedDirectionEval p i (nativeCoeff p i s) t
    (actual_direction_base_separator_nonzero p i s hs t)

variable {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]

def nativeActualSelectedDirectionChartMark
    (p : k × k) (i : Fin 2) (s : R k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0)
    (v : Spec (CommRingCat.of (NativeRankChartRing p i s)) ⟶ Y) (t : k) :
    Spec (CommRingCat.of k) ⟶ Y :=
  Spec.map (CommRingCat.ofHom (nativeRankChartResidue p i s hs t)) ≫ v

abbrev nativeActualSelectedDirectionRestrictionMap
    (p : k × k) (i : Fin 2) (s : R k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0)
    (v : Spec (CommRingCat.of (NativeRankChartRing p i s)) ⟶ Y)
    (M : Y.Modules) (n : ℕ) (t : k) :
    Γ(M,⊤) →ₗ[k] Γ(nativePushPullLine
      ((nativeActualSelectedDirectionChartMark p i s hs v t).ker^n).subschemeι M,⊤) :=
  nativeActualGroundSectionsMap k (nativePushPullLineUnit
    ((nativeActualSelectedDirectionChartMark p i s hs v t).ker^n).subschemeι M)

abbrev nativeActualSelectedDirectionRosterKernel
    {J : Type w} [Fintype J]
    (p : k × k) (i : Fin 2) (s : R k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0)
    (v : Spec (CommRingCat.of (NativeRankChartRing p i s)) ⟶ Y)
    (M : Y.Modules) (b : J → Γ(M,⊤)) (n : ℕ) (t : k) :
    Submodule k (J → k) :=
  ker ((nativeActualSelectedDirectionRestrictionMap p i s hs v M n t).comp
    (Fintype.linearCombination k b))

abbrev nativeActualSelectedDirectionSubspaceKernel
    (p : k × k) (i : Fin 2) (s : R k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0)
    (v : Spec (CommRingCat.of (NativeRankChartRing p i s)) ⟶ Y)
    (M : Y.Modules) (V : Submodule k Γ(M,⊤)) (n : ℕ) (t : k) :
    Submodule k V :=
  ker ((nativeActualSelectedDirectionRestrictionMap p i s hs v M n t).comp V.subtype)

private theorem nativeRankChartResidue_ground
    (p : k × k) (i : Fin 2) (s : R k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0) (t a : k) :
    nativeRankChartResidue p i s hs t (nativeRankChartGround p i s a) = a :=
  (actual_localized_direction_eval_on_coefficient p i (nativeCoeff p i s) t
    (actual_direction_base_separator_nonzero p i s hs t)
    (nativeCoeff p i (MvPolynomial.C a))).trans
      ((actual_direction_eval_on_original_plane_coefficient p i t (MvPolynomial.C a)).trans
        (MvPolynomial.eval_C a))

private theorem selected_actual_mark_section
    (p : k × k) (i : Fin 2) (s : R k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0)
    (v : Spec (CommRingCat.of (NativeRankChartRing p i s)) ⟶ Y)
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (nativeRankChartGround p i s))) (t : k) :
    nativeActualSelectedDirectionChartMark p i s hs v t ≫
      (Y ↘ Spec (CommRingCat.of k)) = 𝟙 (Spec (CommRingCat.of k)) := by
  let ρ := nativeRankChartResidue p i s hs t
  have hρ : ρ.comp (nativeRankChartGround p i s) = RingHom.id k :=
    RingHom.ext (nativeRankChartResidue_ground p i s hs t)
  change (Spec.map (CommRingCat.ofHom ρ) ≫ v) ≫ (Y ↘ Spec (CommRingCat.of k)) = _
  rw [Category.assoc,hv,← Spec.map_comp,← CommRingCat.ofHom_comp,hρ,CommRingCat.ofHom_id,Spec.map_id]

/-- One native roster computes the literal fat restriction kernel of all
linear combinations of the original global sections, at every actual
closed moving slope and every order. The all-order rank theorem is
on that very same roster, not a new set of polynomials. -/
theorem actual_native_global_selected_direction_roster_kernel
    [CharZero k] {J : Type w} [Fintype J]
    (p : k × k) (i : Fin 2) (s : R k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0)
    (v : Spec (CommRingCat.of (NativeRankChartRing p i s)) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (nativeRankChartGround p i s)))
    (M : Y.Modules)
    (e : (pullback v).obj M ≅ nativeUnit (Spec (CommRingCat.of (NativeRankChartRing p i s))))
    (b : J → Γ(M,⊤)) :
    ∃ y : J → NativeChart p i,
      (∀ (n : ℕ) (t : k),
        nativeActualSelectedDirectionRosterKernel p i s hs v M b n t =
          ker ((nativeChartMovingDirectionMatrix p i n y).map
            (Polynomial.evalRingHom t)).mulVecLin) ∧
      (∀ n : ℕ, DirectionMatrixConvexData (fun m => nativeChartMovingDirectionMatrix p i m y) n) := by
  let T := NativeRankChartRing p i s
  let _ : Algebra k T := (nativeRankChartGround p i s).toAlgebra
  have hv' : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k T)) := hv
  let F := nativeActualGlobalAffineFrameCoefficientMap k T v hv' M e
  let z (a : J) : T := F (b a)
  have hLin (x : J → k) :
      F (Fintype.linearCombination k b x) =
        nativeLocalizedDirectionRosterCoefficient p i s z x := by
    rw [Fintype.linearCombination_apply,map_sum]
    unfold nativeLocalizedDirectionRosterCoefficient
    exact Finset.sum_congr rfl (fun a _ => map_smul F (x a) (b a))
  obtain ⟨y,hY,hRank⟩ := actual_native_base_separator_localized_roster_rank_open p i s hs z
  refine ⟨y,?_,hRank⟩
  intro n t
  let ρ := nativeRankChartResidue p i s hs t
  let m := nativeActualSelectedDirectionChartMark p i s hs v t
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : IsClosedImmersion m :=
    isClosedImmersion_of_comp_eq_id (Y ↘ Spec (CommRingCat.of k)) m
      (selected_actual_mark_section p i s hs v hv t)
  let r : T →ₐ[k] k := {
    toRingHom := ρ
    commutes' a := nativeRankChartResidue_ground p i s hs t a }
  have hm : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ v = m := rfl
  obtain ⟨E,hE⟩ := actual_native_global_affine_frame_marked_evaluation k T v hv' M e m r hm n
  apply Submodule.ext
  intro x
  let σ := Fintype.linearCombination k b x
  let β := nativePushPullLineUnit (m.ker^n).subschemeι M
  let zX := nativeLocalizedDirectionRosterCoefficient p i s z x
  have hRead : E (β.app ⊤ σ) = Ideal.Quotient.mk ((RingHom.ker ρ)^n) zX :=
    (hE σ).trans (congrArg (Ideal.Quotient.mk ((RingHom.ker ρ)^n)) (hLin x))
  have hNull : (β.app ⊤ σ = 0) ↔ nativeRingJetZero ρ n zX := by
    change β.app ⊤ σ = 0 ↔ Ideal.Quotient.mk ((RingHom.ker ρ)^n) zX = 0
    exact ⟨fun h => hRead.symm.trans ((congrArg E h).trans (map_zero E)),
      fun h => E.injective ((hRead.trans h).trans (map_zero E).symm)⟩
  have hActual : x ∈ nativeActualSelectedDirectionRosterKernel p i s hs v M b n t ↔
      β.app ⊤ σ = 0 := Iff.rfl
  exact hActual.trans (hNull.trans (hY n t x).symm)

/-- The actual kernel of the native closed restriction on ANY fixed
finite-dimensional section subspace, in particular the original fixed
other-mark constraints, obeys the original one-step convex inequality
on a nonempty principal open of the very same slope parameter. -/
theorem actual_native_global_selected_direction_subspace_convex
    [CharZero k] (p : k × k) (i : Fin 2) (s : R k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0)
    (v : Spec (CommRingCat.of (NativeRankChartRing p i s)) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (nativeRankChartGround p i s)))
    (M : Y.Modules)
    (e : (pullback v).obj M ≅ nativeUnit (Spec (CommRingCat.of (NativeRankChartRing p i s))))
    (V : Submodule k Γ(M,⊤)) [Module.Finite k V] (n : ℕ) :
    ∃ d : Polynomial k, d ≠ 0 ∧ (∃ t : k, d.eval t ≠ 0) ∧
      ∀ t : k, d.eval t ≠ 0 →
        2 * Module.finrank k (nativeActualSelectedDirectionSubspaceKernel p i s hs v M V (n+1) t) ≤
          Module.finrank k (nativeActualSelectedDirectionSubspaceKernel p i s hs v M V n t) +
          Module.finrank k (nativeActualSelectedDirectionSubspaceKernel p i s hs v M V (n+2) t) + 1 := by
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
  have hDim (m : ℕ) (t : k) :
      Module.finrank k (nativeActualSelectedDirectionRosterKernel p i s hs v M b m t) =
      Module.finrank k (nativeActualSelectedDirectionSubspaceKernel p i s hs v M V m t) := by
    let Q := nativeActualSelectedDirectionSubspaceKernel p i s hs v M V m t
    have hKer : nativeActualSelectedDirectionRosterKernel p i s hs v M b m t =
        Q.comap L.toLinearMap := by
      change ker ((nativeActualSelectedDirectionRestrictionMap p i s hs v M m t).comp
        (Fintype.linearCombination k b)) = _
      rw [hComb,← LinearMap.comp_assoc,LinearMap.ker_comp]
    have hRange : Q ≤ LinearMap.range L.toLinearMap := by
      intro z _
      exact ⟨L.symm z,L.apply_symm_apply z⟩
    rw [hKer]
    exact (Submodule.comap_equiv_self_of_inj_of_le L.injective hRange).finrank_eq
  obtain ⟨y,hKer,hRank⟩ :=
    actual_native_global_selected_direction_roster_kernel p i s hs v hv M e b
  obtain ⟨d,hd,hpt,hR⟩ := hRank n
  refine ⟨d,hd,hpt,fun t ht => ?_⟩
  have h := hR t ht
  rw [← hKer (n+1) t,← hKer n t,← hKer (n+2) t] at h
  simpa only [hDim] using h

end
end BiranII.NativeGlobalSelectedDirectionSectionRank
