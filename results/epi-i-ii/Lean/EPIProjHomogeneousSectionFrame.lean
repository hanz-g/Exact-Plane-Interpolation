import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

/-! Actual native twist frame over D(f) of an arbitrary homogeneous
section f, with direct inverse 1/f. In particular f=Aᵈ for the original
sextic degree-six forms gives the real frame of O(6d), not O(d). -/
namespace EPI.ProjHomogeneousSectionFrame

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {D : ℕ} (f : A) (hf : f ∈ 𝒜 D)

def homogeneousFrame (V : (Proj 𝒜).Opens) : Γ(Proj.twistingSheaf 𝒜 (D : ℤ), V) :=
  Proj.toTwistingSheaf 𝒜 rfl V ⟨f,hf⟩

def inverseHomogeneousFrame {V : (Proj 𝒜).Opens} (hV : V ≤ Proj.basicOpen 𝒜 f) :
    Γ(Proj.twistingSheaf 𝒜 (-(D : ℤ)), V) :=
  Proj.twistingSheaf.const (𝒜 := 𝒜) (i := D) (j := 0)
    (add_neg_cancel (D : ℤ)).symm 1 f SetLike.GradedOne.one_mem hf V hV

private def denom {V : (Proj 𝒜).Opens} (hV : V ≤ Proj.basicOpen 𝒜 f) (x : V) :
    Ideal.primeCompl x.val.asHomogeneousIdeal.toIdeal (hp := x.val.isPrime) :=
  ⟨f,hV x.property⟩

theorem homogeneous_inverse_mul_frame {V : (Proj 𝒜).Opens} (hV : V ≤ Proj.basicOpen 𝒜 f) (x : V) :
    (inverseHomogeneousFrame 𝒜 f hf hV).val x * (homogeneousFrame 𝒜 f hf V).val x = 1 := by
  let s := denom 𝒜 f hV x
  have hInv : (inverseHomogeneousFrame 𝒜 f hf hV).val x = Localization.mk (1 : A) s := rfl
  have hPos : (homogeneousFrame 𝒜 f hf V).val x = Localization.mk f 1 :=
    Proj.toTwistingSheaf_apply_apply (𝒜 := 𝒜) (rfl : (D : ℤ) = (D : ℤ)) V ⟨f,hf⟩ x
  have hMul : Localization.mk (1 : A) s * Localization.mk (s : A) 1 = Localization.mk (s : A) s := by
    simpa only [one_mul,mul_one] using Localization.mk_mul (1 : A) (s : A) s 1
  rw [hInv,hPos]
  exact hMul.trans (Localization.mk_self s)

private def toStructure (n : ℤ) (hn : n = 0) (V : (Proj 𝒜).Opens) :
    Γ(Proj.twistingSheaf 𝒜 n,V) ≃ₗ[Γ(Proj 𝒜,V)] Γ(Proj 𝒜,V) := by
  subst n
  exact (Proj.sectionsLinearEquivTwistingSheafZero 𝒜 V).symm

private theorem toStructure_val (n : ℤ) (hn : n = 0) (V : (Proj 𝒜).Opens)
    (s : Γ(Proj.twistingSheaf 𝒜 n,V)) (x : V) :
    (((toStructure 𝒜 n hn V) s).val x).val = s.val x := by
  subst n
  exact Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val (𝒜 := 𝒜) V s x

def homogeneousFrameCoordinate {V : (Proj 𝒜).Opens} (hV : V ≤ Proj.basicOpen 𝒜 f) :
    Γ(Proj.twistingSheaf 𝒜 (D : ℤ), V) →ₗ[Γ(Proj 𝒜,V)] Γ(Proj 𝒜,V) :=
  (toStructure 𝒜 (-(D : ℤ)+D) (neg_add_cancel (D : ℤ)) V).toLinearMap.comp
    (Proj.twistingSheaf.mul 𝒜 V (-(D : ℤ)) (D : ℤ) (inverseHomogeneousFrame 𝒜 f hf hV))

private theorem homogeneousFrameCoordinate_val {V : (Proj 𝒜).Opens} (hV : V ≤ Proj.basicOpen 𝒜 f)
    (s : Γ(Proj.twistingSheaf 𝒜 (D : ℤ), V)) (x : V) :
    ((homogeneousFrameCoordinate 𝒜 f hf hV s).val x).val =
      (inverseHomogeneousFrame 𝒜 f hf hV).val x * s.val x :=
  (toStructure_val 𝒜 (-(D : ℤ)+D) (neg_add_cancel (D : ℤ)) V
    (Proj.twistingSheaf.mul 𝒜 V (-(D : ℤ)) (D : ℤ) (inverseHomogeneousFrame 𝒜 f hf hV) s) x).trans
    (Proj.twistingSheaf.mul_apply (inverseHomogeneousFrame 𝒜 f hf hV) s x)

private theorem homogeneousFrameCoordinate_frame {V : (Proj 𝒜).Opens} (hV : V ≤ Proj.basicOpen 𝒜 f) :
    homogeneousFrameCoordinate 𝒜 f hf hV (homogeneousFrame 𝒜 f hf V) = 1 := by
  refine Subtype.ext (funext (fun (x : V) ↦ HomogeneousLocalization.val_injective _ ?_))
  exact (homogeneousFrameCoordinate_val 𝒜 f hf hV (homogeneousFrame 𝒜 f hf V) x).trans
    ((homogeneous_inverse_mul_frame 𝒜 f hf hV x).trans HomogeneousLocalization.val_one.symm)

private theorem homogeneousFrameCoordinate_smul {V : (Proj 𝒜).Opens} (hV : V ≤ Proj.basicOpen 𝒜 f)
    (s : Γ(Proj.twistingSheaf 𝒜 (D : ℤ), V)) :
    homogeneousFrameCoordinate 𝒜 f hf hV s • homogeneousFrame 𝒜 f hf V = s := by
  apply Proj.twistingSheaf.ext
  intro x
  rw [Proj.twistingSheaf.smul_apply, homogeneousFrameCoordinate_val]
  calc
    _ = ((inverseHomogeneousFrame 𝒜 f hf hV).val x * (homogeneousFrame 𝒜 f hf V).val x) * s.val x :=
      mul_right_comm _ _ _
    _ = s.val x := by rw [homogeneous_inverse_mul_frame,one_mul]

def homogeneousFrameLinearEquiv {V : (Proj 𝒜).Opens} (hV : V ≤ Proj.basicOpen 𝒜 f) :
    Γ(Proj 𝒜,V) ≃ₗ[Γ(Proj 𝒜,V)] Γ(Proj.twistingSheaf 𝒜 (D : ℤ), V) :=
  LinearEquiv.ofLinearMap (LinearMap.toSpanSingleton _ _ (homogeneousFrame 𝒜 f hf V))
    (homogeneousFrameCoordinate 𝒜 f hf hV)
    (LinearMap.ext (homogeneousFrameCoordinate_smul 𝒜 f hf hV))
    (LinearMap.ext (fun a ↦ by
      change homogeneousFrameCoordinate 𝒜 f hf hV (a • homogeneousFrame 𝒜 f hf V) = a
      rw [map_smul,homogeneousFrameCoordinate_frame,smul_eq_mul,mul_one]))

theorem homogeneousFrameLinearEquiv_one {V : (Proj 𝒜).Opens} (hV : V ≤ Proj.basicOpen 𝒜 f) :
    homogeneousFrameLinearEquiv 𝒜 f hf hV 1 = homogeneousFrame 𝒜 f hf V := by
  change (1 : Γ(Proj 𝒜,V)) • homogeneousFrame 𝒜 f hf V = homogeneousFrame 𝒜 f hf V
  exact one_smul (Γ(Proj 𝒜,V)) (homogeneousFrame 𝒜 f hf V)

end
end EPI.ProjHomogeneousSectionFrame
