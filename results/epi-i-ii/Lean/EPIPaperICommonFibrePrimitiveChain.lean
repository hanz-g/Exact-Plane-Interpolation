import EPIPaperICommonSymmetricSaturatedSection
import EPIPaperICommonFibrePrescribedChain

/-! I, §7.5. A fibrewise nonzero map from a line into the closed bundle suffices. Saturation, the quotient line and its frame are automatic. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! An everywhere nonzero map from a line into a rank-two bundle has a line quotient, without smoothness or integrality of the closed curve. -/
open TauCeti.AlgebraicGeometry Presented
variable {B : InvertibleSheaf X} (j : B.obj ⟶ V)

def FibreNonzero : Prop :=
  ∀ x : X, (pullback (X.fromSpecResidueField x)).map j ≠ 0

theorem free_vector (h : FibreNonzero (B:=B) j) :
    zeroFree ((clearLine B).obj V) (((clearLine B).obj V).unitHomEquivTop (asVector (D:=B) j)) := by
  intro x hx
  let f := X.fromSpecResidueField x
  rw [← f.pullbackSectionsLE_top] at hx
  have u := (pull_unit_iff f (asVector (D:=B) j)).mpr hx
  apply h x
  apply untwist_zero f B.dual
  apply (cancel_epi ((pullback f).map (clearUnit B).hom)).mp
  erw [Limits.comp_zero]
  rw [asVector,Functor.map_comp] at u
  exact u

theorem fibrewise_line (h : FibreNonzero (B:=B) j)
    (G : FiniteLocallyFreeSheaf.FixedRank X 2) (y : G.obj.obj = V) :
    ∃ N : InvertibleSheaf X, extendsTo j N.obj := by
  have sat : saturatedSections ((clearLine B).obj V) := by
    change saturatedSections (V ⊗ B.dual.obj)
    rw [← y,← FiniteLocallyFreeSheaf.FixedRank.twist_obj_obj G B.dual]
    exact saturated _
  obtain ⟨M,v,w,t⟩ := sat _ (free_vector (B:=B) j h)
  let F := B.tensorRightDualEquivalence
  let L : InvertibleSheaf X := ⟨F.inverse.obj M.obj,by
    change TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      (B.tensorRightDualEquivalence.inverse.obj M.obj)
    rw [B.tensorRightDualEquivalence_inverse]
    exact TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_tensorObj M.obj B.obj⟩
  refine ⟨L,descends (D:=B) j ?_⟩
  have e : extendsTo (arrowOf _ (((clearLine B).obj V).unitHomEquivTop
      (asVector (D:=B) j))) ((clearLine B).obj L.obj) :=
    change_quotient t (F.counitIso.app M.obj).symm
  erw [arrowOf,((clearLine B).obj V).unitHomEquivTop.symm_apply_apply] at e
  exact e
end

section
/-! The determinant frame and the chosen subline frame automatically supply a frame on the quotient over the same open. -/
open TauCeti.AlgebraicGeometry Presented
variable {B : InvertibleSheaf X} (j : B.obj ⟶ V)
variable {N : InvertibleSheaf X} {q : V ⟶ N.obj} {r : j ≫ q = 0}

def determinant_quotient_frame (t : (ShortComplex.mk j q r).ShortExact) (a : LineFrame B.obj U)
    (ε : (_root_.SheafOfModules.exteriorPower X.sheaf 2).obj V ≅ T)
    (l : LineFrame T U) : LineFrame N.obj U := by
  let k := (β_ N.obj B.obj) ≪≫ wedgeIso (L:=B) (N:=N) t ≪≫ ε
  let u := l.via k.symm
  let f := twistFrame N.obj a
  exact a.untwist u (f.symm u.section₀) (f.apply_symm_apply u.section₀)
end

section
/-! On the special curve a fibrewise nonzero map in the prescribed direction is enough. Neither a globally chosen quotient nor a local frame of that quotient is part of the input. -/
open TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    [Flat (X ↘ Spec (.of (PowerSeries K)))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ X} [C.Over (Spec (.of K))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    (H₀ : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
variable [V.IsQuasicoherent] {w : ℕ → ℕ} {σ : Spec (.of (PowerSeries K)) ⟶ X}
variable {Z : Scheme.{u}} {F : Type u} [Field F] [Algebra L F] [Z.Over (Spec (.of F))]
    (π : Z ⟶ Y) (G : IsPullback π (Z ↘ Spec (.of F)) (Y ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L F))))
open Presented
variable {D M A : InvertibleSheaf X}
    (s : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _) (cart : σ.ker.IsEffectiveCartier)
include G H H₀ s cart
open EPI.FastChain.Specialization
variable [C.IsProjectiveOver K] (hc : topologicalKrullDim C < (2 : ℕ))
    {B : InvertibleSheaf C} (V₀ : FiniteLocallyFreeSheaf.FixedRank C 2)
    (j : B.obj ⟶ V₀.obj.obj) (h₀ : FibreNonzero (B:=B) j)
    (x : (pullback i).obj D.obj ≅ B.obj)
    (ε : (_root_.SheafOfModules.exteriorPower C.sheaf 2).obj V₀.obj.obj ≅ (pullback i).obj M.obj)
    {Tw : C.Modules} (tA : (pullback i).obj A.obj ≅ Tw)
    {O : C.Opens} (h : IsAffineOpen O)
    (a : LineFrame B.obj O) (vol : LineFrame ((pullback i).obj M.obj) O)
    (l : LineFrame Tw O) (d : Pair V₀.obj.obj O)
    (u : ((σ.ker.comap i).support : Set C) ⊆ O)
    (dir : d.repr (j.app O a.section₀) true ∈ ((σ.ker.comap i).ideal ⟨O,h⟩)^3)
include hc x ε tA vol h₀ u dir
open EPI.FastChain.EqualRay EPI.Incidence.Coble.ActualTail
variable {r n : ℕ} {t : EPI.Moment.Rotation.Model r n}
  {S : Subdivision t} {z : Fin 3 → K} {E : ℤ}
attribute [local instance] openAlgebra

set_option maxRecDepth 7500 in
theorem primitive_chain [IsDomain Γ(C,O)]
    (b : Pair V₀.obj.obj O) (φ : Polynomial K →ₐ[K] Γ(C,O)) (c : Γ(C,O)ˣ)
    (ht : φ Polynomial.X ≠ 0) (hn : ¬ IsUnit (φ Polynomial.X))
    (he : (σ.ker.comap i).ideal ⟨O,h⟩ = Ideal.span {φ Polynomial.X})
    (hd : d.repr (b true - b false) true ∈ ((σ.ker.comap i).ideal ⟨O,h⟩)^3)
    (hz : Function.Injective z) (hz₀ : ∀ j, z j ≠ 0)
    (check : ∀ f ∈ chartSpace K h d l (σ.ker.comap i) (EPI.FastChain.EqualRay.weight t) t.r.n,
        f ≠ 0 → (symPow V₀.obj.obj t.r.n ⊗ Tw).presheaf.map O.leTop.op f ≠ 0 ∧
        ∃ p : ℕ → Polynomial K, Branches.{u} S z E p ∧
          ∀ j : Fin (t.r.n+1), coords h b l f j = (c : Γ(C,O)) * φ (p j.val)) :
    ∃ p : Spec (.of F) ⟶ Z, p ≫ (Z ↘ Spec (.of F)) = 𝟙 _ ∧
      p.ker = (σ.ker.comap g).comap π ∧
      anyBound F (lineOn π (lineOn g M)) p.ker (EPI.FastChain.EqualRay.weight t)
        (t.a-1) (lineOn π (lineOn g A)) (Module.finrank K (Space t z E)) := by
  obtain ⟨N,q,w,r⟩ := fibrewise_line (B:=B) j h₀ V₀ rfl
  let v := determinant_quotient_frame (B:=B) (N:=N) j r a ε vol
  let R : EPI.ExtRow B.obj N.obj := ⟨V₀.obj.obj,j,q,w,r⟩
  exact prescribed_chain g H H₀ π G (D:=D) (M:=M) (A:=A)
    s cart hc R x ε tA h a v l d u dir (S:=S) (E:=E) b φ c ht hn he hd hz hz₀ check
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
