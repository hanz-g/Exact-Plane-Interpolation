import EPIPaperICommonLineCoverGlobalEquivalence

/-! I, §§7–8. A single direct-image inclusion plus a parameter and the images of the rescaled frame vectors detects the restriction and computes all its coefficients. The sheaf at the nodes need not be locally free. -/

namespace EPI.FastChain.LineCover
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {O : Y.Opens} {F : X.Modules} {M : Y.Modules}
    {ι : Type} {K : Type u} [Field K] {ν : Y ⟶ X}
    {ρ : F ⟶ (pushforward ν).obj M}

section
/-! Transport from an arbitrary sheaf on the central curve to a sheaf on its normalization by a single map into the direct image. -/
def topImage (ρ : F ⟶ (pushforward ν).obj M) (s : Γ(F,⊤)) : Γ(M,⊤) :=
  ρ.app ⊤ s

def onImage (ρ : F ⟶ (pushforward ν).obj M) (U : X.Opens) :
    (sectionsFunctor U).obj F →ₛₗ[(ν.app U).hom] (sectionsFunctor (ν ⁻¹ᵁ U)).obj M :=
  (ModuleCat.semilinearMapAddEquiv (ν.app U).hom _ _).symm (ρ.val.app (op U))

theorem onImage_injective [Mono ρ] (U : X.Opens) : Function.Injective (onImage ρ U) :=
  (ModuleCat.mono_iff_injective _).mp ((sectionsFunctor U).map_mono ρ)

theorem topImage_injective [Mono ρ] : Function.Injective (topImage ρ) :=
  onImage_injective (ρ:=ρ) ⊤

theorem onImage_restrict (s : Γ(F,⊤)) (j : ν ⁻¹ᵁ U ⟶ O) :
    onImage ρ U (F.presheaf.map U.leTop.op s) =
    shrink M j (M.presheaf.map O.leTop.op (topImage ρ s)) := by
  exact (Hom.naturality_apply ρ U.leTop s).trans
    (nested M (topImage ρ s) O.leTop j (ν ⁻¹ᵁ U).leTop).symm
end

section
/-! On the marked open, check only the coordinate and the images of individual rescaled basis vectors. This suffices on every combination. -/
variable [Y.Over (Spec (.of K))] [Fintype ι] [DecidableEq ι]
    {A : AffineFrame K ι M O} {j : ν ⁻¹ᵁ U ⟶ O}
    {L : (ι → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj F}
    {φ : Polynomial K →+* Γ(X,U)} {D : ι → Γ(X,U)}
attribute [local instance] openAlgebra

structure ScaledBasis (ρ : F ⟶ (pushforward ν).obj M) (j : ν ⁻¹ᵁ U ⟶ O)
    (A : AffineFrame K ι M O) (L : (ι → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj F)
    (φ : Polynomial K →+* Γ(X,U)) (D : ι → Γ(X,U)) : Prop where
  parameter : (ν.app U).hom.comp φ = A.onOverlap j
  vectors : ∀ i, onImage ρ U (L (Pi.single i (D i))) = shrink M j (A.basis i)

theorem ScaledBasis.pack (h : ScaledBasis ρ j A L φ D) (p : ι → Polynomial K) :
    onImage ρ U (L (fun i => D i * φ (p i))) = shrink M j (A.pack p) := by
  have e : (fun i => D i * φ (p i)) = ∑ i : ι, φ (p i) • Pi.single i (D i) := by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · rw [Pi.single_eq_same,mul_comm]
    · intro i _ hi
      rw [Pi.single_eq_of_ne (Ne.symm hi),mul_zero]
    · simp
  rw [e]
  change _ = shrink M j (A.basis.equivFun.symm (fun i => A.poly (p i)))
  rw [A.basis.equivFun_symm_apply]
  simp only [_root_.map_sum,L.map_smul,map_smulₛₗ,h.vectors]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun r : Γ(Y,ν ⁻¹ᵁ U) => r • shrink M j (A.basis i))
    (DFunLike.congr_fun h.parameter (p i))
end

section
/-! Derive the chart expansion of every global section from the single sheaf monomorphism. It also detects nonvanishing on the marked open. -/
variable [Y.Over (Spec (.of K))] [Fintype ι] [DecidableEq ι]
    {A : AffineFrame K ι M O} {j : ν ⁻¹ᵁ U ⟶ O}
    {L : (ι → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj F}
    {φ : Polynomial K →+* Γ(X,U)} {D : ι → Γ(X,U)}
attribute [local instance] openAlgebra
variable [Mono ρ]

theorem ScaledBasis.display (h : ScaledBasis ρ j A L φ D) (s : Γ(F,⊤)) :
    L (fun i => D i * φ (A.read (topImage ρ s) i)) = F.presheaf.map U.leTop.op s := by
  apply onImage_injective (ρ:=ρ) U
  rw [h.pack,A.on_global,onImage_restrict s j]

theorem ScaledBasis.coordinates (h : ScaledBasis ρ j A L φ D) (s : Γ(F,⊤)) (i : ι) :
    L.symm (F.presheaf.map U.leTop.op s) i = D i * φ (A.read (topImage ρ s) i) :=
  congrFun ((LinearEquiv.symm_apply_eq L).mpr (h.display s).symm) i

theorem ScaledBasis.nonzero [IsDomain Γ(X,U)] (h : ScaledBasis ρ j A L φ D)
    {O' : Y.Opens} {B : AffineFrame K ι M O'} {d : ι → ℤ} (g : Diagonal A B d)
    (hφ : Function.Injective φ) (hd : ∀ i, D i ≠ 0) {s : Γ(F,⊤)} (hs : s ≠ 0) :
    F.presheaf.map U.leTop.op s ≠ 0 := by
  intro hz
  apply hs
  apply topImage_injective (ρ:=ρ)
  apply g.detects
  have z : topImage ρ (0:Γ(F,⊤)) = 0 := _root_.map_zero (onImage ρ ⊤)
  rw [z,_root_.map_zero]
  funext i
  have e := h.coordinates s i
  erw [hz,L.symm.map_zero,Pi.zero_apply] at e
  apply hφ
  rw [Pi.zero_apply,_root_.map_zero]
  exact (mul_eq_zero.mp e.symm).resolve_left (hd i)
end

section
/-! A coordinate that remains a nonzero nonunit detects all polynomials. No second assumption on the induced ring homomorphism. -/
open Polynomial in
theorem injective_parameter {R : Type u} [CommRing R] [IsDomain R] {φ : K[X] →+* R}
    (h : φ Polynomial.X ≠ 0) (u : ¬ IsUnit (φ Polynomial.X)) :
    Function.Injective φ := by
  intro p q he
  by_contra ne
  have a : φ (Polynomial.X-C 0) ≠ 0 := by simpa using h
  have b : ¬ IsUnit (φ (Polynomial.X-C 0)) := by simpa using u
  have w := (branch_order (f:=p-q) (n:=(p-q).natDegree+1) a b).mp
    (by rw [map_sub φ p q,he,sub_self];exact dvd_zero _)
  rw [_root_.map_zero,sub_zero] at w
  have z := natDegree_le_of_dvd w (sub_ne_zero.mpr ne)
  rw [natDegree_X_pow] at z
  omega
end

end
end EPI.FastChain.LineCover
