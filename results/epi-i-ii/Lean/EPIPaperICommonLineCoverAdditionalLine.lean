import EPIPaperICommonLineCoverRelativeTwist

/-! I, §8.1. The new line gives the full special comparison and the geometric generic twist. No second marked comparison is assumed. -/

namespace EPI.FastChain.LineCover
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti TauCeti.AlgebraicGeometry EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
open scoped AlgebraicGeometry TensorProduct
universe u
variable {X Y C : Scheme.{u}} {U : X.Opens} {V : X.Modules}
    {m : ℕ} {w : ℕ → ℕ} {g : Y ⟶ X} {i : C ⟶ X}
variable {T : X.Modules} {ι : Type}
open EPI.Incidence.Coble.TwoWeights.Lift (together)

section
/-! The marked comparison for the second rank follows on the special fibre, including the same cubic-order change of basis. -/
open EqualRay
variable {d n : ℕ} {t : EPI.Moment.Rotation.Model d n}
    {W : ModuleCat.{u} Γ(C,i ⁻¹ᵁ U)}
variable {K : Type u} [Field K] {Z : Scheme.{u}} [Z.Over (Spec (.of K))]
    {ν : Z ⟶ C} {M : Z.Modules} {O O' : Z.Opens}
    {ρ : (pullback i).obj V ⟶ (pushforward ν).obj M} [Mono ρ]
    {j : ν ⁻¹ᵁ (i ⁻¹ᵁ U) ⟶ O}
    {A : AffineFrame K (Fin t.a) M O} {B : AffineFrame K (Fin t.a) M O'}
    {P Q : Module.Basis Bool Γ(C,i ⁻¹ᵁ U) W}
    {φ : Polynomial K →+* Γ(C,i ⁻¹ᵁ U)} {c : Γ(C,i ⁻¹ᵁ U)ˣ}
    {D₀ : Fin t.a → Γ(C,i ⁻¹ᵁ U)} {E : ℤ}
    [IsDomain Γ(Z,O ⊓ O')] {q : Spec (.of K) ⟶ Z} [QuasiCompact q]
attribute [local instance] openAlgebra

theorem RelativeFrame.special_tensor (D : RelativeFrame g i V U t.r.n)
    (h : Diagonal A B (orderDegree t E))
    (r : ScaledBasis ρ j A (markedFrame t D.closed P Q) φ
      (fun k => (c:Γ(C,i ⁻¹ᵁ U)) * D₀ k))
    (bij : Function.Bijective (ν.app (i ⁻¹ᵁ U)))
    (a : IsAffineOpen O) (b : IsAffineOpen O')
    (hq : q ≫ (Z ↘ Spec (.of K)) = 𝟙 _) (cq : q.ker.IsEffectiveCartier)
    (v : ⊤ ≤ q ⁻¹ᵁ O) (w : ⊤ ≤ q ⁻¹ᵁ O')
    {J : InvertibleSheaf X} (e : LineFrame J.obj U)
    (δ : (pullback ν).obj ((pullback i).obj J.obj) ≅ (withPole cq).obj) :
    ∃ (ρ' : (pullback i).obj (V ⊗ J.obj) ⟶ (pushforward ν).obj (M ⊗ (withPole cq).obj))
      (_ : Mono ρ') (A' : AffineFrame K (Fin t.a) (M ⊗ (withPole cq).obj) O)
      (B' : AffineFrame K (Fin t.a) (M ⊗ (withPole cq).obj) O') (c' : Γ(C,i ⁻¹ᵁ U)ˣ),
      Diagonal A' B' (orderDegree t (E+1)) ∧
      ScaledBasis ρ' j A' (markedFrame t (D.tensor e).closed P Q) φ
        (fun k => (c':Γ(C,i ⁻¹ᵁ U)) * D₀ k) := by
  obtain ⟨l,l',c',h',r'⟩ := h.special_point r bij a b hq cq v w (e.onPreimage i)
    (tensorFibre i V J.obj).hom (D.marked_tensor e P Q) δ
  let f : (pullback i).obj (V ⊗ J.obj) ≅
      (pullback i).obj V ⊗ (lineOn i J).obj := tensorFibre i V J.obj
  have y := through_twist_mono ρ (lineOn i J) f.hom δ
  exact ⟨_,y,_,_,c',h',r'⟩
end

section
/-! Only the identification of the additional line on the geometric generic fibre is new. The scalar twist from the first test is transported automatically. -/
def raisedTwist {Z : Scheme.{u}} (π : Z ⟶ Y)
    {L : InvertibleSheaf Y} {J : InvertibleSheaf X}
    {B Q : InvertibleSheaf Z}
    (l : (lineOn π L).obj ≅ B.obj)
    (q : (lineOn π (lineOn g J)).obj ≅ Q.obj) :
    (lineOn π (L ⊗ lineOn g J)).obj ≅ (Q ⊗ B).obj :=
  tensorFibre π L.obj (lineOn g J).obj ≪≫ (l ⊗ᵢ q) ≪≫ β_ B.obj Q.obj
end

end
end EPI.FastChain.LineCover
