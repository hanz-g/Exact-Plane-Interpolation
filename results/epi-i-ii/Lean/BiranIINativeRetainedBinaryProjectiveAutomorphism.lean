import BiranIINativeRetainedBinaryFormEquiv
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! A genuine projective attaching-line automorphism associated to an
invertible binary coordinate change. It acts on the actual retained
labels in the original τ hyperplane, not on a substitute plane or
abstract seam. Degree-preservation and the literal inverse are
checked; the native O(d) action is consumed separately. -/
namespace BiranII.NativeRetainedBinaryProjectiveAutomorphism
open AlgebraicGeometry CategoryTheory MvPolynomial
open BiranII BiranII.ActualTauFirstAttachingTopForm
open BiranII.NativeRetainedBinaryFormEquiv
open BiranII.NativeAttachingBinaryProjectiveFractions
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "P" => (MvPolynomial RetainedLabels k)
local notation "G" => (MvPolynomial.homogeneousSubmodule RetainedLabels k)

def retainedLinearCoord (g : (k × k) →ₗ[k] (k × k)) (a : RetainedLabels) : P :=
  C (retainedBinaryEvaluation k (g (1,0)) a) * X (retainedAxis 0) +
    C (retainedBinaryEvaluation k (g (0,1)) a) * X (retainedAxis 1)

theorem actual_retained_linear_coord_degree (g : (k × k) →ₗ[k] (k × k)) (a : RetainedLabels) :
    retainedLinearCoord k g a ∈ G 1 := by
  unfold retainedLinearCoord
  rw [← MvPolynomial.smul_eq_C_mul,← MvPolynomial.smul_eq_C_mul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (MvPolynomial.X_mem_homogeneousSubmodule _))
    (Submodule.smul_mem _ _ (MvPolynomial.X_mem_homogeneousSubmodule _))

theorem actual_retained_linear_coord_eval (g : (k × k) →ₗ[k] (k × k))
    (a : RetainedLabels) (q : k × k) :
    MvPolynomial.eval (retainedBinaryEvaluation k q) (retainedLinearCoord k g a) =
      retainedBinaryEvaluation k (g q) a := by
  have h0 : retainedBinaryEvaluation k q (retainedAxis 0) = q.1 := by
    simp [retainedBinaryEvaluation,retainedAxis]
  have h1 : retainedBinaryEvaluation k q (retainedAxis 1) = q.2 := by
    simp [retainedBinaryEvaluation,retainedAxis]
  have hq : q = q.1 • ((1,0) : k × k) + q.2 • ((0,1) : k × k) := by
    apply Prod.ext <;> simp
  have hg : g q = q.1 • g (1,0) + q.2 • g (0,1) :=
    (congrArg g hq).trans (by rw [map_add,map_smul,map_smul])
  rw [retainedLinearCoord,map_add,map_mul,map_mul,eval_C,eval_C,eval_X,eval_X,h0,h1,hg]
  by_cases ha : a.val = some 0
  · simp only [retainedBinaryEvaluation,ite_eq_left ha,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    ring
  · simp only [retainedBinaryEvaluation,ite_eq_right ha,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    ring

def retainedLinearSubstitution (g : (k × k) →ₗ[k] (k × k)) : P →ₐ[k] P :=
  MvPolynomial.aeval (retainedLinearCoord k g)

theorem actual_retained_linear_substitution_eval (g : (k × k) →ₗ[k] (k × k))
    (p : P) (q : k × k) :
    MvPolynomial.eval (retainedBinaryEvaluation k q) (retainedLinearSubstitution k g p) =
      MvPolynomial.eval (retainedBinaryEvaluation k (g q)) p := by
  change ((MvPolynomial.eval (retainedBinaryEvaluation k q)).comp
    (MvPolynomial.eval₂Hom MvPolynomial.C (retainedLinearCoord k g))) p = _
  rw [MvPolynomial.comp_eval₂Hom]
  have hC : (MvPolynomial.eval (retainedBinaryEvaluation k q)).comp MvPolynomial.C = RingHom.id k := by
    ext a
    simp
  rw [hC]
  have hCoords : (fun a => MvPolynomial.eval (retainedBinaryEvaluation k q) (retainedLinearCoord k g a)) =
      retainedBinaryEvaluation k (g q) :=
    funext fun a => actual_retained_linear_coord_eval k g a q
  rw [hCoords]
  rfl

def retainedLinearSubstitutionGraded (g : (k × k) →ₗ[k] (k × k)) : G →+*ᵍ G where
  toRingHom := (retainedLinearSubstitution k g).toRingHom
  map_mem := by
    intro n p hp
    have hh : p.IsWeightedHomogeneous (fun _ : RetainedLabels => (1 : ℕ)) n := by
      simpa only [nsmul_eq_mul,mul_one,Nat.cast_id] using
        ((mem_homogeneousSubmodule _ _).mp hp).isWeightedHomogeneous_const (1 : ℕ)
    exact hh.aeval_mem (actual_retained_linear_coord_degree k g)

theorem actual_retained_homogeneous_eq_of_eval [Infinite k] (d : ℕ) (f g : G d)
    (h : ∀ q : k × k, MvPolynomial.eval (retainedBinaryEvaluation k q) f.val =
      MvPolynomial.eval (retainedBinaryEvaluation k q) g.val) : f = g := by
  let e := nativeRetainedBinaryFormEquiv k d
  obtain ⟨c,rfl⟩ := e.surjective f
  obtain ⟨c',rfl⟩ := e.surjective g
  have hPoly : polynomialChart k (d+1) c = polynomialChart k (d+1) c' := by
    apply Polynomial.funext
    intro z
    have hz := h (z,1)
    change MvPolynomial.eval (retainedBinaryEvaluation k (z,1)) (retainedBinaryFormMap k d c).val =
      MvPolynomial.eval (retainedBinaryEvaluation k (z,1)) (retainedBinaryFormMap k d c').val at hz
    rw [actual_retained_binary_form_value,actual_retained_binary_form_value] at hz
    exact (univ_chart c z).symm.trans (hz.trans (univ_chart c' z))
  have hc : c = c' := by
    funext j
    exact (polynomialChart_coeff c j).symm.trans
      ((congrArg (fun f : Polynomial k => f.coeff j.val) hPoly).trans (polynomialChart_coeff c' j))
  exact congrArg e hc

theorem actual_retained_linear_substitution_leftInverse [Infinite k]
    (g : (k × k) ≃ₗ[k] (k × k)) :
    Function.LeftInverse (retainedLinearSubstitutionGraded k g.symm.toLinearMap)
      (retainedLinearSubstitutionGraded k g.toLinearMap) := by
  have hAlg : (retainedLinearSubstitution k g.symm.toLinearMap).comp
      (retainedLinearSubstitution k g.toLinearMap) = AlgHom.id k P := by
    apply MvPolynomial.algHom_ext
    intro a
    let p : G 1 := ⟨(retainedLinearSubstitution k g.symm.toLinearMap)
      (retainedLinearSubstitution k g.toLinearMap (X a)),
      (retainedLinearSubstitutionGraded k g.symm.toLinearMap).map_mem
        ((retainedLinearSubstitutionGraded k g.toLinearMap).map_mem
          (MvPolynomial.X_mem_homogeneousSubmodule a))⟩
    let q : G 1 := ⟨X a,MvPolynomial.X_mem_homogeneousSubmodule a⟩
    have hpq : p = q := by
      apply actual_retained_homogeneous_eq_of_eval k 1
      intro z
      change MvPolynomial.eval (retainedBinaryEvaluation k z)
        (retainedLinearSubstitution k g.symm.toLinearMap
          (retainedLinearSubstitution k g.toLinearMap (X a))) =
        MvPolynomial.eval (retainedBinaryEvaluation k z) (X a)
      rw [actual_retained_linear_substitution_eval,actual_retained_linear_substitution_eval]
      change MvPolynomial.eval (retainedBinaryEvaluation k (g (g.symm z))) (X a) = _
      rw [g.apply_symm_apply]
    exact congrArg Subtype.val hpq
  intro p
  exact DFunLike.congr_fun hAlg p

def actualRetainedProjectiveLinearIso [Infinite k] (g : (k × k) ≃ₗ[k] (k × k)) :
    Proj G ≅ Proj G :=
  Proj.mapIso (retainedLinearSubstitutionGraded k g.toLinearMap)
    (retainedLinearSubstitutionGraded k g.symm.toLinearMap)
    (by exact actual_retained_linear_substitution_leftInverse k g.symm)
    (actual_retained_linear_substitution_leftInverse k g)

theorem actual_retained_projective_linear_iso_ground [Infinite k]
    (g : (k × k) ≃ₗ[k] (k × k)) :
    (actualRetainedProjectiveLinearIso k g).hom ≫ Proj.toSpecCoeff (R := k) G =
      Proj.toSpecCoeff (R := k) G := by
  rw [actualRetainedProjectiveLinearIso,Proj.mapIso_hom]
  apply Proj.map_toSpecCoeff
  intro c
  apply Subtype.ext
  change retainedLinearSubstitution k g.toLinearMap (C c) = C c
  simp [retainedLinearSubstitution]
end
end BiranII.NativeRetainedBinaryProjectiveAutomorphism
