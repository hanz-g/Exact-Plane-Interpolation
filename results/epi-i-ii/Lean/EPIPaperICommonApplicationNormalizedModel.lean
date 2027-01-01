import EPIPaperICommonLineCoverGeometricSpecialization
import EPIPaperICommonApplicationEqualFastTestsBoth
import EPIPaperICommonEqualRayFixedModel

/-! I, §§7.5–8.1, A. The two coherent degenerations on a fixed model, including the incidences with the actual determinant, suffice for Theorem A. Neither a dimension hypothesis nor a matching surjectivity at the nodes is part of the data. -/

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
/-! I, A. The lower and upper rank tests may use different residue fields and marked degenerations. -/
variable {j n : ℕ} {t : EPI.Moment.Rotation.Model j n}
    {k k' : Type u} [Field k] [Field k'] [CharZero k] [CharZero k']
    {z₀ : Fin 3 → k} {z₁ : Fin 3 → k'}

theorem MarkedRows.two_normalized (ha : ∀ i, z₀ i ≠ 0) (ha' : ∀ i, z₁ i ≠ 0)
    (a : anyBound K (conormalBundle A.C.cartier) A.markAtThree
      (EPI.FastChain.EqualRay.weight t) (t.a-1) (A.fastOn (AlgebraicGerm.EqualRay.system j n))
      (finrank k (Space t z₀ (pair (AlgebraicGerm.EqualRay.system j n) fast))))
    {q₀ : SpecOf K ⟶ A.C.ideal.subscheme} {q₁ : q₀.ker.IsEffectiveCartier}
    (hq : q₀ ≫ (A.C.ideal.subscheme ↘ Spec (.of K)) = 𝟙 _)
    (b : anyBound K (conormalBundle A.C.cartier) A.markAtThree
      (EPI.FastChain.EqualRay.weight t) (t.a-1)
      (withPole q₁ ⊗ A.fastOn (AlgebraicGerm.EqualRay.system j n))
      (finrank k' (Space t z₁ (pair (AlgebraicGerm.EqualRay.system j n) fast + 1)))) :
    A.firstAux (AlgebraicGerm.EqualRay.system j n) (AlgebraicGerm.EqualRay.powers t) t.z ∧
    A.onePole (AlgebraicGerm.EqualRay.system j n) (AlgebraicGerm.EqualRay.powers t) t.z
      (fastNeed (AlgebraicGerm.EqualRay.system j n) (AlgebraicGerm.EqualRay.powers t) t.z).toNat := by
  have e := (equal_dimensions t ha).1
  have s := (equal_dimensions t ha').2
  rw [e] at a
  constructor
  · unfold MarkedRows.firstAux
    simp only [Int.toNat_natCast]
    exact a
  refine ⟨q₀,q₁,hq,?_⟩
  simp only [AlgebraicGerm.EqualRay.powers,Int.toNat_natCast]
  exact ⟨_,s.le,b⟩
end

section
/-! I, A. A witness consists of an actual coherent family, its generic identification and one marked comparison on the normalization. It contains no dimension hypothesis. -/
open EPI.FastChain.LineCover TauCeti TauCeti.AlgebraicGeometry
open CategoryTheory Opposite
attribute [local instance] openAlgebra
variable {J : Scheme.{u}} [J.Over (Spec (.of K))]
    {H : J.IdealSheafData} {M₀ L₀ : InvertibleSheaf J}
    {k : Type u} [Field k] {z₀ : Fin 3 → k} {E : ℤ}
    {d₀ n : ℕ} {t : EPI.Moment.Rotation.Model d₀ n}

set_option maxRecDepth 5500 in
inductive NormalizedFamily (K : Type u) [Field K] {J : Scheme.{u}} [J.Over (Spec (.of K))]
    (M₀ : InvertibleSheaf J) (H : J.IdealSheafData) (L₀ : InvertibleSheaf J)
    {d₀ n : ℕ} (t : EPI.Moment.Rotation.Model d₀ n) {k : Type u} [Field k]
    (z₀ : Fin 3 → k) (E : ℤ) : Prop where
  | specialize {X Y C : Scheme.{u}} {U : X.Opens} {V : X.Modules}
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

set_option maxRecDepth 5500 in
theorem NormalizedFamily.bound (h : NormalizedFamily K M₀ H L₀ t z₀ E) :
    anyBound K M₀ H (EPI.FastChain.EqualRay.weight t) (t.a-1) L₀
      (Module.finrank k (Space t z₀ E)) := by
  cases h with
  | specialize a b sσ inside cart π G R D ht h r hx hu he hd δ T d₁ v l iso e hm htw mark =>
    subst H
    exact via_isos (RelativeFrame.geometric_bound a b sσ inside cart π G R D ht h r
      hx hu he hd δ T d₁ v l iso e) hm htw
end

section
/-! I, A. A fixed marked model on which exhibiting two coherent degenerations at the selected orders suffices for all ten-point systems in Theorem A. -/
def MarkedRows.twoFamilies (A : MarkedRows v f s) {j n : ℕ}
    (t : EPI.Moment.Rotation.Model j n) : Prop :=
  (∃ (k : Type u) (_ : Field k) (_ : CharZero k) (z : Fin 3 → k),
    (∀ i, z i ≠ 0) ∧ NormalizedFamily K (conormalBundle A.C.cartier) A.markAtThree
      (A.fastOn (AlgebraicGerm.EqualRay.system j n)) t z
      (pair (AlgebraicGerm.EqualRay.system j n) fast)) ∧
  ∃ (q₀ : SpecOf K ⟶ A.C.ideal.subscheme) (q₁ : q₀.ker.IsEffectiveCartier),
    q₀ ≫ (A.C.ideal.subscheme ↘ Spec (.of K)) = 𝟙 _ ∧
    ∃ (k : Type u) (_ : Field k) (_ : CharZero k) (z : Fin 3 → k),
      (∀ i, z i ≠ 0) ∧ NormalizedFamily K (conormalBundle A.C.cartier) A.markAtThree
        (withPole q₁ ⊗ A.fastOn (AlgebraicGerm.EqualRay.system j n)) t z
        (pair (AlgebraicGerm.EqualRay.system j n) fast + 1)

theorem MarkedRows.twoFamilies.test {j n : ℕ} {t : EPI.Moment.Rotation.Model j n}
    (h : A.twoFamilies t) :
    A.firstAux (AlgebraicGerm.EqualRay.system j n) (AlgebraicGerm.EqualRay.powers t) t.z ∧
    A.onePole (AlgebraicGerm.EqualRay.system j n) (AlgebraicGerm.EqualRay.powers t) t.z
      (fastNeed (AlgebraicGerm.EqualRay.system j n) (AlgebraicGerm.EqualRay.powers t) t.z).toNat := by
  obtain ⟨⟨k,_,_,z,hz,a⟩,q,q₁,hq,k',_,_,z',hz',b⟩ := h
  exact MarkedRows.two_normalized hz hz' a.bound hq b.bound

open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.ActualSecondGeometry EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.GeometricNef EPI.Incidence.Coble.AlgebraicGerm
attribute [local instance] baseLaurent geometricAlgebraic
universe w
variable [CharZero K] [IsAlgClosed K]

theorem normalized_model (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ AlgebraicMarking e v y W ∧
        FullPair (s:=s) (μ:=μ) P V W ∧
        ∃ A : MarkedRows v f s, A.fixedFast ∧
          ((∀ d n : ℕ, 8208 ≤ n → EPI.Tail.Strip d n →
            ∃ t : EPI.Moment.Rotation.Model d n, Selected v d n t ∧ A.twoFamilies t) →
          ∀ {L : Type w} [Field L] {p : Ten → L × L},
            EPI.Ten.VeryGeneral p → TheoremOneOne p) := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,r,h,A,_,_,l,_⟩ := effective_model e
  refine ⟨v,f,s,P,T,H,μ,n,V,y,W,c,r,h,A,l,?_⟩
  intro b L _ p g
  refine theorem_A H h l n ?_ g
  intro d m hm u
  obtain ⟨t,ht,x⟩ := b d m hm u
  exact ⟨t,ht,x.test⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
