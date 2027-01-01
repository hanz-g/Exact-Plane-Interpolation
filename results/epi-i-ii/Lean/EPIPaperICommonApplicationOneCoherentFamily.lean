import EPIPaperICommonLineCoverAdditionalLine
import EPIPaperICommonApplicationNormalizedModel

/-! I, A. A single coherent family together with one line through a smooth point supplies both normalized tests. This suffices on the fixed model for all selected orders. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable {A : MarkedRows v f s}
open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image EPI.NativeSymmetricLineSheaf
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open BinaryFrame.Presented EPI.FastChain.EqualRay
open EPI.Incidence.Coble.AlgebraicGerm.EqualRay
open EPI.Incidence.Coble.ActualTail

section
/-! I, §8.1. One coherent model and one additional line give both normalized specializations on the geometric generic fibre. -/
open EPI.FastChain.LineCover TauCeti TauCeti.AlgebraicGeometry
open CategoryTheory Opposite
attribute [local instance] openAlgebra
variable {J : Scheme.{u}} [J.Over (Spec (.of K))]
    {H : J.IdealSheafData} {M₀ L₀ Q₀ : InvertibleSheaf J}
    {k : Type u} [Field k] {z₀ : Fin 3 → k} {E : ℤ}
    {d₀ n : ℕ} {t : EPI.Moment.Rotation.Model d₀ n}
open EPI.Incidence.Coble.TwoWeights.Lift (together)

set_option maxRecDepth 5500 in
inductive SingleFamily (K : Type u) [Field K] {J : Scheme.{u}} [J.Over (Spec (.of K))]
    (M₀ : InvertibleSheaf J) (H : J.IdealSheafData) (L₀ Q₀ : InvertibleSheaf J)
    {d₀ n : ℕ} (t : EPI.Moment.Rotation.Model d₀ n) {k : Type u} [Field k]
    (z₀ : Fin 3 → k) (E : ℤ) : Prop where
  | of_point {X Y C : Scheme.{u}} {U : X.Opens} {V : X.Modules}
    {g : Y ⟶ X} {i : C ⟶ X}
    [X.Over (Spec (.of (PowerSeries k)))]
    [C.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of (PowerSeries k)))]
    [V.IsFinitePresentation]
    [Mono (V.globalSectionsSmul (baseRingToGlobalSections (PowerSeries k) X PowerSeries.X))]
    {L : Type u} [Field L] [Algebra (PowerSeries k) L] [IsFractionRing (PowerSeries k) L]
    [Y.Over (Spec (.of L))]
    (a : IsPullback i (C ↘ Spec (.of k)) (X ↘ Spec (.of (PowerSeries k)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=k)))))
    (b : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries k)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) L))))
    {σ : Spec (.of (PowerSeries k)) ⟶ X} (sσ : σ ≫ (X ↘ Spec (.of (PowerSeries k))) = 𝟙 _)
    (inside : ⊤ ≤ σ ⁻¹ᵁ U) (cart : σ.ker.IsEffectiveCartier)
    {Z : Scheme.{u}} [Z.Over (Spec (.of k))] {ν : Z ⟶ C} [ν.IsOver (Spec (.of k))]
    {M : Z.Modules} {O O' : Z.Opens} {ρ : (Scheme.Modules.pullback i).obj V ⟶ (pushforward ν).obj M}
    [Mono ρ] {j : ν ⁻¹ᵁ (i ⁻¹ᵁ U) ⟶ O} {A : AffineFrame k (Fin t.a) M O}
    {B : AffineFrame k (Fin t.a) M O'} [IsDomain Γ(C,i ⁻¹ᵁ U)]
    {φ : Polynomial k →+* Γ(C,i ⁻¹ᵁ U)} {c : Γ(C,i ⁻¹ᵁ U)ˣ}
    {W : ModuleCat.{u} Γ(C,i ⁻¹ᵁ U)} {P Q : Module.Basis Bool Γ(C,i ⁻¹ᵁ U) W}
    [Algebra L K]
    (π : J ⟶ Y) (G : IsPullback π (J ↘ Spec (.of K)) (Y ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L K))))
    {D' N M' : InvertibleSheaf Y} (R : EPI.ExtRow D'.obj N.obj) [R.E.IsQuasicoherent]
    {l₀ : LineFrame D'.obj (g ⁻¹ᵁ U)}
    (D : RelativeFrame g i V U t.r.n)
    {x : Γ(X,U)} (ht : σ.ker.ideal ⟨U,D.aff⟩ = Ideal.span {x})
    (h : Diagonal A B (orderDegree t E))
    (r : ScaledBasis ρ j A (markedFrame t D.closed P Q) φ
      (fun k => (c:Γ(C,i ⁻¹ᵁ U)) * φ (EPI.Moment.Line.clear t.a t.P z₀ k.val)))
    (hx : φ Polynomial.X ≠ 0) (hu : ¬ IsUnit (φ Polynomial.X))
    (he : (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩ = Ideal.span {φ Polynomial.X})
    (hd : Q.repr (P true - P false) true ∈ ((σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩)^3)
    (δ : D'.obj ⊗ N.obj ≅ M'.obj) (T : InvertibleSheaf Y)
    (d₁ : Pair R.E (g ⁻¹ᵁ U)) (v : Adapted R.i R.p l₀ d₁)
    (l : LineFrame T.obj (g ⁻¹ᵁ U))
    (iso : (Scheme.Modules.pullback g).obj V ≅ symPow R.E t.r.n ⊗ T.obj)
    (e : D.generic = binaryFrame D.gen d₁ l iso)
    (hm : (lineOn π M').obj ≅ M₀.obj) (htw : (lineOn π T).obj ≅ L₀.obj)
    (mark : (σ.ker.comap g).comap π = H)
    [IsDomain Γ(Z,O ⊓ O')] {q : Spec (.of k) ⟶ Z} [QuasiCompact q]
    (bij : Function.Bijective (ν.app (i ⁻¹ᵁ U))) (a₀ : IsAffineOpen O) (a₁ : IsAffineOpen O')
    (hq : q ≫ (Z ↘ Spec (.of k)) = 𝟙 _) (cq : q.ker.IsEffectiveCartier)
    (v₀ : ⊤ ≤ q ⁻¹ᵁ O) (v₁ : ⊤ ≤ q ⁻¹ᵁ O')
    (LQ : InvertibleSheaf X) (eQ : LineFrame LQ.obj U)
    (qsp : (Scheme.Modules.pullback ν).obj ((Scheme.Modules.pullback i).obj LQ.obj) ≅
      (withPole cq).obj)
    (qge : (lineOn π (lineOn g LQ)).obj ≅ Q₀.obj)

set_option maxRecDepth 5500 in
theorem SingleFamily.pair (h : SingleFamily K M₀ H L₀ Q₀ t z₀ E) :
    NormalizedFamily K M₀ H L₀ t z₀ E ∧ NormalizedFamily K M₀ H (Q₀ ⊗ L₀) t z₀ (E+1) := by
  cases h with
  | @of_point X₁ Y₁ C₁ U₁ V₁ g₁ i₁ _ _ _ _ _ _ _ _ _ _ a b _ sσ inside cart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π G _ _ _ R _ _ D _ ht h r hx hu he hd δ T d₁ v l iso e hm htw mark
      _ _ _ bij a₀ a₁ hq cq v₀ v₁ LQ eQ qsp qge =>
    refine ⟨.specialize a b sσ inside cart π G R D ht h r hx hu he hd δ T d₁ v l iso e
      hm htw mark,?_⟩
    obtain ⟨ρ',hρ',A',B',c',w,o⟩ := D.special_tensor h r bij a₀ a₁ hq cq v₀ v₁ eQ qsp
    have := twist_coherent V₁ LQ
    have := twist_regular (F:=V₁) LQ (baseRingToGlobalSections (PowerSeries k) _ PowerSeries.X)
    exact .specialize a b sσ inside cart π G R (D.tensor eQ) ht w o hx hu he hd δ
      (T ⊗ lineOn g₁ LQ) d₁ v (together l (eQ.onPreimage g₁)) (tensorPresentation iso LQ.obj)
      (D.generic_tensor iso d₁ l eQ e) hm (raisedTwist π htw qge) mark
end

section
/-! I, A. A single family with one point suffices at each selected order. The existential quantifiers are taken before asking for either dimension. -/
variable {j n : ℕ} {t : EPI.Moment.Rotation.Model j n}

def MarkedRows.oneFamily (A : MarkedRows v f s) {j n : ℕ}
    (t : EPI.Moment.Rotation.Model j n) : Prop :=
  ∃ (q₀ : SpecOf K ⟶ A.C.ideal.subscheme) (q₁ : q₀.ker.IsEffectiveCartier),
    q₀ ≫ (A.C.ideal.subscheme ↘ Spec (.of K)) = 𝟙 _ ∧
    ∃ (k : Type u) (_ : Field k) (_ : CharZero k) (z : Fin 3 → k),
      (∀ i, z i ≠ 0) ∧ SingleFamily K (conormalBundle A.C.cartier) A.markAtThree
        (A.fastOn (AlgebraicGerm.EqualRay.system j n)) (withPole q₁) t z
        (pair (AlgebraicGerm.EqualRay.system j n) fast)

theorem MarkedRows.oneFamily.both (h : A.oneFamily t) : A.twoFamilies t := by
  obtain ⟨q,c,hq,k,hk,ch,z,hz,b⟩ := h
  obtain ⟨l,r⟩ := b.pair
  exact ⟨⟨k,hk,ch,z,hz,l⟩,q,c,hq,k,hk,ch,z,hz,r⟩

open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.GeometricNef
attribute [local instance] baseLaurent geometricAlgebraic
variable {v₀ : Ten → Geometric K × Geometric K} {f₀ s₀ : Bin (Geometric K)}
    {A₀ : MarkedRows v₀ f₀ s₀}

theorem tested_from_one_family
    (h : ∀ d n : ℕ, 8208 ≤ n → EPI.Tail.Strip d n →
      ∃ t : EPI.Moment.Rotation.Model d n, Selected v₀ d n t ∧ A₀.oneFamily t) :
    AlgebraicGerm.EqualRay.Tested A₀ := by
  intro d n j b
  obtain ⟨t,u,w⟩ := h d n j b
  exact ⟨t,u,w.both.test⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
