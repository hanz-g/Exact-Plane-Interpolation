import BiranIIOriginalTauFirstPlaneLabels
import EPIPaperICriticalProjectiveX0WeightFrame

/-! The actual same original normalized marked direction is the
ordinary affine point of the true X0 parameterization. This is an
equality of scheme arrows, not just a point equality. -/
namespace BiranII.OriginalTauFirstPointEvaluation
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open BiranII.OriginalTauFirstPlaneLabels EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

variable (k : Type u) [Field k]
local notation "G" => (MvPolynomial.homogeneousSubmodule (Fin 3) k)
local notation "H" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)

theorem actual_tau_first_point_coeff
    (φ : Away H (MvPolynomial.X none) →+* k) (dir : Fin 2 → k)
    (hRatio : ∀ j, φ (TauCeti.MvPolynomial.awayXRatio (R := k) none (some j)) = dir j)
    (hScalar : ∀ r, φ (algebraMap k (Away H (MvPolynomial.X none)) r) = r) :
    φ.comp (tauFirstPlaneAwayCoeff k) =
      (MvPolynomial.eval dir).comp (xZeroDehom k) := by
  let a : MvPolynomial (Fin 3) k →ₐ[k] Away G (MvPolynomial.X (0 : Fin 3)) :=
    MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := k) (0 : Fin 3))
  let ψ := φ.comp (tauFirstPlaneAwayCoeff k)
  let e := (MvPolynomial.eval dir).comp (xZeroDehom k)
  have he : (xZeroDehom k).comp a.toRingHom =
      (TauCeti.dehomogenize (R := k) (0 : Fin 3)).toRingHom :=
    RingHom.lift_comp_aeval_awayXRatio
      (TauCeti.dehomogenize (R := k) (0 : Fin 3)).toRingHom 0 (dehom_xZero k)
  let d : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
    TauCeti.dehomogenize (R := k) (0 : Fin 3)
  have hRight : e.comp a.toRingHom = (MvPolynomial.eval dir).comp d.toRingHom := calc
    _ = (MvPolynomial.eval dir).comp ((xZeroDehom k).comp a.toRingHom) :=
      RingHom.comp_assoc a.toRingHom (xZeroDehom k) (MvPolynomial.eval dir)
    _ = _ := congrArg
      (fun δ : MvPolynomial (Fin 3) k →+* MvPolynomial (Fin 2) k => (MvPolynomial.eval dir).comp δ) he
  have hLeft : ψ.comp a.toRingHom = (MvPolynomial.eval dir).comp d.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change φ (tauFirstPlaneAwayCoeff k (a (MvPolynomial.C r))) = MvPolynomial.eval dir (d (MvPolynomial.C r))
      have ha : a (MvPolynomial.C r) = algebraMap k (Away G (MvPolynomial.X (0 : Fin 3))) r :=
        a.commutes r
      have hd : d (MvPolynomial.C r) = MvPolynomial.C r := d.commutes r
      rw [ha,tau_first_plane_away_scalar,hScalar,hd,MvPolynomial.eval_C]
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · change φ (tauFirstPlaneAwayCoeff k (a (MvPolynomial.X (0 : Fin 3)))) =
          MvPolynomial.eval dir (d (MvPolynomial.X (0 : Fin 3)))
        have ha : a (MvPolynomial.X (0 : Fin 3)) = 1 := by
          change MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := k) (0 : Fin 3))
            (MvPolynomial.X (0 : Fin 3)) = _
          rw [MvPolynomial.aeval_X,TauCeti.MvPolynomial.awayXRatio_self]
        have hd : d (MvPolynomial.X (0 : Fin 3)) = 1 := by
          change TauCeti.dehomogenize (R := k) (0 : Fin 3) (MvPolynomial.X 0) = _
          rw [TauCeti.dehomogenize_X,Fin.insertNth_apply_same]
        simp only [ha,hd,map_one]
      · change φ (tauFirstPlaneAwayCoeff k (a (MvPolynomial.X j.succ))) =
          MvPolynomial.eval dir (d (MvPolynomial.X j.succ))
        have ha : a (MvPolynomial.X j.succ) =
            TauCeti.MvPolynomial.awayXRatio (R := k) 0 j.succ :=
          MvPolynomial.aeval_X _ _
        have hd : d (MvPolynomial.X j.succ) = MvPolynomial.X j := by
          change TauCeti.dehomogenize (R := k) (0 : Fin 3)
            (MvPolynomial.X ((0 : Fin 3).succAbove j)) = _
          rw [TauCeti.dehomogenize_X,Fin.insertNth_apply_succAbove]
        rw [ha,tau_first_plane_away_ratio,hRatio,hd,MvPolynomial.eval_X]
  have hc : ψ.comp a.toRingHom = e.comp a.toRingHom := hLeft.trans hRight.symm
  apply RingHom.ext
  intro z
  obtain ⟨n,F,hF,rfl⟩ := Away.mk_surjective G (xZero_degree k) z
  have hFn : F ∈ G n := by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using hF
  have hHom : F.IsHomogeneous n := (mem_homogeneousSubmodule _ _).mp hFn
  have hEval := hHom.aeval_awayXRatio (0 : Fin 3)
  have h := RingHom.congr_fun hc F
  change ψ (a F) = e (a F) at h
  rw [hEval] at h
  exact h

theorem actual_tau_first_point_scheme
    (s : Spec (CommRingCat.of k) ⟶ Proj H)
    (φ : Away H (MvPolynomial.X none) →+* k) (dir : Fin 2 → k)
    (hs : s = Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι H (MvPolynomial.X none) (MvPolynomial.X_mem_homogeneousSubmodule none) Nat.one_pos)
    (hRatio : ∀ j, φ (TauCeti.MvPolynomial.awayXRatio (R := k) none (some j)) = dir j)
    (hScalar : ∀ r, φ (algebraMap k (Away H (MvPolynomial.X none)) r) = r) :
    s ≫ (tauFirstPlaneIso k).hom = Spec.map (CommRingCat.ofHom (MvPolynomial.eval dir)) ≫
      xZeroParameterization k := by
  rw [hs,Category.assoc,tau_first_plane_away_square,← Category.assoc,
    ← Spec.map_comp,← CommRingCat.ofHom_comp,actual_tau_first_point_coeff k φ dir hRatio hScalar,
    CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  rfl

end
end BiranII.OriginalTauFirstPointEvaluation
