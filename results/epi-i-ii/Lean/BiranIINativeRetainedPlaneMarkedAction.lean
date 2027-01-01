import BiranIINativeRetainedPlaneExtension
import EPIActualPolynomialPlaneRationalMarks

/-! The actual rational marks used on the original labelled exceptional
plane are transported by the *same* native plane extension as the
retained P¹ action. This proves an equality of scheme morphisms,
not just an equality of coordinates or support points. -/
namespace BiranII.NativeRetainedPlaneMarkedAction
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open EPIOneMarkedRees EPI.ActualPolynomialPlaneRationalMarks
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open BiranII.OriginalTauFirstPlaneLabels
open BiranII.ActualTauFirstAttachingTopForm
open BiranII.NativeRetainedBinaryFormEquiv
open BiranII.NativeRetainedBinaryProjectiveAutomorphism
open BiranII.NativeRetainedPlaneExtension
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "P" => (MvPolynomial (Option (Fin 2)) k)
local notation "D" => (MvPolynomial RetainedLabels k)
local notation "G" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "τ" => (MvPolynomial.X (none : Option (Fin 2)) : P)
local notation "A" => (Away G τ)

def planeMarkCoordinates (p : k × k) : Option (Fin 2) → k
  | none => 1
  | some j => markCoordinate p j

def planeHomogeneousEval (p : k × k) : P →+* k :=
  MvPolynomial.eval (planeMarkCoordinates k p)

theorem planeHomogeneousEval_tau (p : k × k) :
    planeHomogeneousEval k p τ = 1 := by
  simp [planeHomogeneousEval,planeMarkCoordinates]

theorem actual_plane_mark_coordinate_retained (p : k × k) :
    (planeMarkCoordinates k p ∘ (Subtype.val : RetainedLabels → Option (Fin 2))) =
      retainedBinaryEvaluation k p := by
  funext a
  rcases a with ⟨j,hj⟩
  cases j with
  | none => exact (hj rfl).elim
  | some j =>
    fin_cases j <;> rfl

theorem actual_plane_eval_retained_rename (p : k × k) (f : D) :
    planeHomogeneousEval k p (planeRetainedRename k f) =
      MvPolynomial.eval (retainedBinaryEvaluation k p) f := by
  change MvPolynomial.eval (planeMarkCoordinates k p)
    (MvPolynomial.rename Subtype.val f) = _
  rw [MvPolynomial.eval_rename,actual_plane_mark_coordinate_retained]

theorem actual_plane_homogeneous_eval_substitution
    (g : (k × k) →ₗ[k] (k × k)) (p : k × k) (f : P) :
    planeHomogeneousEval k p (planeLinearSubstitution k g f) =
      planeHomogeneousEval k (g p) f := by
  have hh : (planeHomogeneousEval k p).comp (planeLinearSubstitution k g).toRingHom =
      planeHomogeneousEval k (g p) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change planeHomogeneousEval k p (planeLinearSubstitution k g (C c)) =
        planeHomogeneousEval k (g p) (C c)
      simp [planeHomogeneousEval,planeLinearSubstitution]
    · intro j
      change planeHomogeneousEval k p (planeLinearSubstitution k g (X j)) =
        planeHomogeneousEval k (g p) (X j)
      cases j with
      | none =>
        rw [planeLinearSubstitution_X_none,planeHomogeneousEval_tau,planeHomogeneousEval_tau]
      | some j =>
        rw [planeLinearSubstitution_X_some,actual_plane_eval_retained_rename,
          actual_retained_linear_substitution_eval,MvPolynomial.eval_X]
        rw [planeHomogeneousEval,MvPolynomial.eval_X]
        exact (congrFun (actual_plane_mark_coordinate_retained k (g p)) (retainedAxis j)).symm
  exact DFunLike.congr_fun hh f

def planeMarkAwayEval (p : k × k) : A →+* k :=
  Away.lift G (planeHomogeneousEval k p) ((planeHomogeneousEval_tau k p).symm ▸ isUnit_one)

theorem actual_plane_mark_away_eval_ratio (p : k × k) (j : Option (Fin 2)) :
    planeMarkAwayEval k p (TauCeti.MvPolynomial.awayXRatio (R := k) none j) =
      planeMarkCoordinates k p j := by
  have h := DFunLike.congr_fun
    (RingHom.lift_comp_aeval_awayXRatio (planeHomogeneousEval k p) none
      (planeHomogeneousEval_tau k p)) (MvPolynomial.X j)
  change planeMarkAwayEval k p
    (MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := k) none) (X j)) =
      MvPolynomial.eval (planeMarkCoordinates k p) (X j) at h
  rwa [MvPolynomial.aeval_X,MvPolynomial.eval_X] at h

theorem actual_plane_mark_away_eval_scalar (p : k × k) (c : k) :
    planeMarkAwayEval k p (algebraMap k A c) = c := by
  have h := DFunLike.congr_fun
    (RingHom.lift_comp_aeval_awayXRatio (planeHomogeneousEval k p) none
      (planeHomogeneousEval_tau k p)) (MvPolynomial.C c)
  change planeMarkAwayEval k p
    (MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := k) none) (C c)) =
      MvPolynomial.eval (planeMarkCoordinates k p) (C c) at h
  rwa [MvPolynomial.aeval_C,MvPolynomial.eval_C] at h

theorem actual_plane_mark_away_eval_mk (p : k × k) (n : ℕ) (f : P)
    (hf : f ∈ G (n • (1 : ℕ))) :
    planeMarkAwayEval k p (Away.mk G (MvPolynomial.X_mem_homogeneousSubmodule none) n f hf) =
      planeHomogeneousEval k p f := by
  have hh : f.IsHomogeneous n := (mem_homogeneousSubmodule _ _).mp
    (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using hf)
  have h := hh.aeval_awayXRatio (none : Option (Fin 2))
  change MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := k) none) f =
    Away.mk G (MvPolynomial.X_mem_homogeneousSubmodule none) n f hf at h
  rw [← h]
  exact DFunLike.congr_fun (RingHom.lift_comp_aeval_awayXRatio
    (planeHomogeneousEval k p) none (planeHomogeneousEval_tau k p)) f

theorem actual_plane_mark_away_eval_tau_chart (p : k × k) :
    (planeMarkAwayEval k p).comp (tauFirstPlaneAwayCoeff k) =
      (MvPolynomial.eval (markCoordinate p)).comp (xZeroDehom k) := by
  have hNorm : ((planeMarkAwayEval k p).comp (tauFirstPlaneAwayCoeff k)).comp
      (xZeroNormalize k).toRingHom = MvPolynomial.eval (markCoordinate p) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change planeMarkAwayEval k p (tauFirstPlaneAwayCoeff k (xZeroNormalize k (C c))) =
        MvPolynomial.eval (markCoordinate p) (C c)
      rw [show xZeroNormalize k (C c) = algebraMap k (NativeChart k) c from
        (xZeroNormalize k).commutes c,tau_first_plane_away_scalar,
        actual_plane_mark_away_eval_scalar,MvPolynomial.eval_C]
    · intro j
      change planeMarkAwayEval k p (tauFirstPlaneAwayCoeff k (xZeroNormalize k (X j))) =
        MvPolynomial.eval (markCoordinate p) (X j)
      rw [xZeroNormalize,MvPolynomial.aeval_X,tau_first_plane_away_ratio,
        actual_plane_mark_away_eval_ratio,MvPolynomial.eval_X]
      rfl
  apply RingHom.ext
  intro z
  obtain ⟨f,rfl⟩ := xZeroNormalize_surjective k z
  change planeMarkAwayEval k p (tauFirstPlaneAwayCoeff k (xZeroNormalize k f)) =
    MvPolynomial.eval (markCoordinate p) (xZeroDehom k (xZeroNormalize k f))
  have h : xZeroDehom k (xZeroNormalize k f) = f :=
    DFunLike.congr_fun (xZeroDehom_xZeroNormalize k) f
  rw [h]
  exact DFunLike.congr_fun hNorm f

theorem actual_plane_mark_away_eval_native (p : k × k) :
    Spec.map (CommRingCat.ofHom (planeMarkAwayEval k p)) ≫
      Proj.awayι G τ (MvPolynomial.X_mem_homogeneousSubmodule none) Nat.one_pos =
      actualPolynomialPlaneMark k p := by
  apply (cancel_mono (tauFirstPlaneIso k).hom).mp
  simp only [Category.assoc,tau_first_plane_away_square,actual_polynomial_plane_mark_chart,
    xZeroParameterization,← Spec.map_comp_assoc,← CommRingCat.ofHom_comp]
  rw [actual_plane_mark_away_eval_tau_chart]

def planeExtensionAwayMap (g : (k × k) →ₗ[k] (k × k)) : A →+* A :=
  (Away.equivOfEq G (show planeLinearSubstitutionGraded k g τ = τ from
    planeLinearSubstitution_X_none k g)).toRingHom.comp
      (Away.map (planeLinearSubstitutionGraded k g) τ)

theorem actual_plane_mark_away_eval_move (g : (k × k) →ₗ[k] (k × k)) (p : k × k) :
    (planeMarkAwayEval k p).comp (planeExtensionAwayMap k g) =
      planeMarkAwayEval k (g p) := by
  apply RingHom.ext
  intro z
  obtain ⟨n,f,hf,rfl⟩ := Away.mk_surjective _
    (MvPolynomial.X_mem_homogeneousSubmodule (none : Option (Fin 2))) z
  simp only [planeExtensionAwayMap,RingHom.comp_apply,RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv,Away.map_mk,Away.equivOfEq_mk]
  rw [actual_plane_mark_away_eval_mk,actual_plane_mark_away_eval_mk]
  exact actual_plane_homogeneous_eval_substitution k g p f

private theorem transport_plane_away {s t : P} (h : s = t)
    (hs : s ∈ G 1) (ht : t ∈ G 1) :
    Spec.map (CommRingCat.ofHom (Away.equivOfEq (R := k) G h).toRingHom) ≫
      Proj.awayι G s hs Nat.one_pos = Proj.awayι G t ht Nat.one_pos := by
  subst t
  have hid : CommRingCat.ofHom (Away.equivOfEq (R := k) G (rfl : s = s)).toRingHom =
      𝟙 (CommRingCat.of (Away G s)) := rfl
  rw [hid,Spec.map_id,Category.id_comp]

theorem actual_plane_extension_away_square [Infinite k] (g : (k × k) ≃ₗ[k] (k × k)) :
    Proj.awayι G τ (MvPolynomial.X_mem_homogeneousSubmodule none) Nat.one_pos ≫
      (actualRetainedPlaneIso k g).hom =
      Spec.map (CommRingCat.ofHom (planeExtensionAwayMap k g.toLinearMap)) ≫
        Proj.awayι G τ (MvPolynomial.X_mem_homogeneousSubmodule none) Nat.one_pos := by
  let ρ := planeLinearSubstitutionGraded k g.toLinearMap
  have hs : Function.Surjective ρ :=
    (actual_plane_linear_substitution_leftInverse k g.symm).surjective
  let hp : HomogeneousIdeal.irrelevant G ≤ (HomogeneousIdeal.irrelevant G).map ρ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective ρ hs
  have hMap : (actualRetainedPlaneIso k g).hom = Proj.map ρ hp := rfl
  let hm : τ ∈ G 1 := MvPolynomial.X_mem_homogeneousSubmodule none
  have hτ : ρ τ = τ := planeLinearSubstitution_X_none k g.toLinearMap
  have he := transport_plane_away k hτ (GradedRingHom.map_mem ρ hm) hm
  rw [← he,Category.assoc,hMap,Proj.awayι_comp_map,← Spec.map_comp_assoc,← CommRingCat.ofHom_comp]
  exact (congrArg (fun f : Spec (CommRingCat.of A) ⟶ Proj G =>
    Spec.map (CommRingCat.ofHom (planeExtensionAwayMap k g.toLinearMap)) ≫ f) he).symm

theorem actual_retained_plane_iso_mark [Infinite k]
    (g : (k × k) ≃ₗ[k] (k × k)) (p : k × k) :
    actualPolynomialPlaneMark k p ≫ (actualRetainedPlaneIso k g).hom =
      actualPolynomialPlaneMark k (g p) := by
  rw [← actual_plane_mark_away_eval_native k p,← actual_plane_mark_away_eval_native k (g p)]
  rw [Category.assoc,actual_plane_extension_away_square,← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp,actual_plane_mark_away_eval_move]

end
end BiranII.NativeRetainedPlaneMarkedAction
