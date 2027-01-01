import EPIPaperICommonLineCoverSignedOverlap

/-! I, §§7–8. Two-open gluing and base-field linear coordinates on sections of an actual sheaf of modules. Restriction in a basis with diagonal transition. -/

namespace EPI.FastChain.LineCover
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {U O : X.Opens} {M : X.Modules} {ι : Type} {K : Type u} [Field K]

section
/-! Two actual opens on a scheme. Glue sections in an arbitrary sheaf of modules, using only the restriction on their common open. -/
def Joint (a : Γ(M,U)) (b : Γ(M,O)) : Prop :=
  M.presheaf.map (SplitChart.left U O).op a = M.presheaf.map (SplitChart.right U O).op b

theorem Joint.symm {a : Γ(M,U)} {b : Γ(M,O)} (h : Joint a b) : Joint b a := by
  let k : O ⊓ U ⟶ U ⊓ O := homOfLE (inf_comm _ _).le
  unfold Joint at h ⊢
  rw [← nested M b (SplitChart.right U O) k (SplitChart.left O U),
    ← nested M a (SplitChart.left U O) k (SplitChart.right O U),h]

theorem Joint.glue {a : Γ(M,U)} {b : Γ(M,O)} (h : Joint a b) (cover : U ⊔ O = ⊤) :
    ∃! s : Γ(M,⊤), M.presheaf.map U.leTop.op s = a ∧ M.presheaf.map O.leTop.op s = b := by
  let W : Bool → X.Opens := fun i => Bool.rec U O i
  let F : TopCat.Sheaf Ab.{u} (X : TopCat.{u}) := ⟨M.presheaf,M.isSheaf⟩
  let p : ∀ i, F.obj.obj (op (W i)) := by
    intro i
    cases i
    · exact a
    · exact b
  have z : TopCat.Presheaf.IsCompatible F.obj W p := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact h
    · exact h.symm
    · rfl
  have k : (⊤ : X.Opens) ≤ iSup W := by
    rw [← cover]
    exact sup_le (le_iSup W false) (le_iSup W true)
  obtain ⟨s,hs,us⟩ := TopCat.Sheaf.existsUnique_gluing' F W ⊤ (fun i => (W i).leTop) k p z
  refine ⟨s,⟨hs false,hs true⟩,?_⟩
  rintro y ⟨hy,hz⟩
  apply us
  intro i
  cases i
  · exact hy
  · exact hz

theorem joint_global (s : Γ(M,⊤)) :
    Joint (M.presheaf.map U.leTop.op s) (M.presheaf.map O.leTop.op s) :=
  (nested M s U.leTop (SplitChart.left U O) (U ⊓ O).leTop).trans
    (nested M s O.leTop (SplitChart.right U O) (U ⊓ O).leTop).symm
end

section
/-! Polynomial coordinates of sections in a frame on an actual open. The coefficient map on global sections is linear over the base field. -/
variable [X.Over (Spec (.of K))] [Fintype ι]
attribute [local instance] openAlgebra

structure AffineFrame (K : Type u) [Field K] [X.Over (Spec (.of K))] (ι : Type)
    (M : X.Modules) (U : X.Opens) where
  poly : Polynomial K ≃ₐ[K] Γ(X,U)
  basis : Module.Basis ι Γ(X,U) ((sectionsFunctor U).obj M)

namespace AffineFrame
variable (a : AffineFrame K ι M U)

def coord (s : Γ(M,U)) (i : ι) := a.poly.symm (a.basis.repr s i)

def pack (p : ι → Polynomial K) : Γ(M,U) :=
  a.basis.equivFun.symm (fun i => a.poly (p i))

theorem coord_pack (p : ι → Polynomial K) : a.coord (a.pack p) = p := by
  funext i
  change a.poly.symm (a.basis.equivFun (a.basis.equivFun.symm (fun j => a.poly (p j))) i) = p i
  rw [LinearEquiv.apply_symm_apply,AlgEquiv.symm_apply_apply]

theorem pack_coord (s : Γ(M,U)) : a.pack (a.coord s) = s := by
  unfold pack coord
  simp only [AlgEquiv.apply_symm_apply]
  exact a.basis.equivFun.symm_apply_apply _

def read : Γ(M,⊤) →ₗ[K] (ι → Polynomial K) where
  toFun s := a.coord (M.presheaf.map U.leTop.op s)
  map_add' s t := by
    funext i
    simp only [coord,_root_.map_add,Pi.add_apply]
    erw [a.basis.repr.map_add,Finsupp.add_apply,_root_.map_add]
  map_smul' r s := by
    funext i
    change a.coord (M.presheaf.map U.leTop.op (baseRingToGlobalSections K X r • s)) i =
      r • a.coord (M.presheaf.map U.leTop.op s) i
    unfold coord
    erw [Scheme.Modules.map_smul,a.basis.repr.map_smul,Finsupp.smul_apply]
    exact a.poly.symm.toLinearEquiv.map_smul r _

end AffineFrame
end

section
/-! Restrictions in a diagonal frame are semilinear. It suffices to specify the transition of each basis vector. -/
variable [X.Over (Spec (.of K))] [Fintype ι]
attribute [local instance] openAlgebra
variable {W : X.Opens}

namespace AffineFrame
variable (a : AffineFrame K ι M U) (j : W ⟶ U)

def onOverlap : Polynomial K →+* Γ(X,W) :=
  (baseMap j).comp a.poly.toRingEquiv.toRingHom

theorem restrict_pack (c : Module.Basis ι Γ(X,W) ((sectionsFunctor W).obj M))
    (t : ι → Γ(X,W)) (e : ∀ i, shrink M j (a.basis i) = t i • c i)
    (p : ι → Polynomial K) :
    c.equivFun (shrink M j (a.pack p)) = fun i => a.onOverlap j (p i) * t i := by
  rw [← LinearEquiv.eq_symm_apply,c.equivFun_symm_apply]
  change shrink M j (a.basis.equivFun.symm (fun i => a.poly (p i))) = _
  rw [a.basis.equivFun_symm_apply]
  simp only [_root_.map_sum,map_smulₛₗ,e,← mul_smul]
  rfl

end AffineFrame

def power (x y : Γ(X,W)) (d : ℤ) : Γ(X,W) := x^d.toNat * y^(-d).toNat

omit [X.Over (Spec (.of K))] in
theorem power_match {φ ψ : Polynomial K →+* Γ(X,W)} (a : Reciprocal φ ψ)
    (d : ℤ) (f g : Polynomial K) :
    φ f = ψ g * power (φ Polynomial.X) (ψ Polynomial.X) d ↔ Match φ ψ d f g := by
  unfold Match power
  have e : ψ Polynomial.X ^ (-d).toNat * φ Polynomial.X ^ (-d).toNat = 1 := by
    rw [← mul_pow,mul_comm,a.inverse,one_pow]
  have r : ψ g * (φ Polynomial.X ^ d.toNat * ψ Polynomial.X ^ (-d).toNat) *
      φ Polynomial.X ^ (-d).toNat = ψ g * φ Polynomial.X ^ d.toNat := by
    rw [mul_assoc,mul_assoc,e,mul_one]
  exact ⟨fun h => by rw [h,r],fun h => (a.unit.pow _).mul_right_cancel (h.trans r.symm)⟩
end

end
end EPI.FastChain.LineCover
