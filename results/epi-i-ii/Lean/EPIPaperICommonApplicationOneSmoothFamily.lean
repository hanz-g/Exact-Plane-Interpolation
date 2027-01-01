import EPIPaperICommonApplicationOneCoherentFamily
import EPIPaperICommonLineCoverMarkedCoordinate

/-! I, §§7–8. A single lower comparison on a smooth marked chart gives both tests, with no pole, extra line, or principal equation supplied as data. -/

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
/-! One smooth marked chart of the coherent lower family supplies the entire shifted comparison, including the extra point and line on the actual geometric generic curve. -/
open EPI.FastChain.LineCover TauCeti TauCeti.AlgebraicGeometry
open CategoryTheory Opposite
attribute [local instance] openAlgebra
variable {J : Scheme.{u}} [J.Over (Spec (.of K))]
    {H : J.IdealSheafData} {M₀ L₀ : InvertibleSheaf J}
    {k : Type u} [Field k] {z₀ : Fin 3 → k} {E : ℤ}
    {d₀ n : ℕ} {t : EPI.Moment.Rotation.Model d₀ n}

set_option maxRecDepth 5500 in
inductive SmoothFamily (K : Type u) [Field K] {J : Scheme.{u}} [J.Over (Spec (.of K))]
    (M₀ : InvertibleSheaf J) (H : J.IdealSheafData) (L₀ : InvertibleSheaf J)
    {d₀ n : ℕ} (t : EPI.Moment.Rotation.Model d₀ n) {k : Type u} [Field k]
    (z₀ : Fin 3 → k) (E : ℤ) : Prop where
  | of_chart {X Y C : Scheme.{u}} {U : X.Opens} {V : X.Modules}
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
    (inside : ⊤ ≤ σ ⁻¹ᵁ U)
    [SmoothOfRelativeDimension 1 (U.ι ≫ (X ↘ Spec (.of (PowerSeries k))))]
    {Z : Scheme.{u}} [Z.Over (Spec (.of k))] {ν : Z ⟶ C} [ν.IsOver (Spec (.of k))]
    {M : Z.Modules} {O O' : Z.Opens} {ρ : (Scheme.Modules.pullback i).obj V ⟶ (pushforward ν).obj M}
    [Mono ρ] {j : ν ⁻¹ᵁ (i ⁻¹ᵁ U) ⟶ O} {A : AffineFrame k (Fin t.a) M O}
    {B : AffineFrame k (Fin t.a) M O'}
    [IsIntegral Z] [IsIso (ν ∣_ (i ⁻¹ᵁ U))] [IsSeparated (Z ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (Z ↘ Spec (.of k))]
    (a₀ : IsAffineOpen O) (a₁ : IsAffineOpen O')
    {φ : Polynomial k →+* Γ(C,i ⁻¹ᵁ U)} {c : Γ(C,i ⁻¹ᵁ U)ˣ}
    {W : ModuleCat.{u} Γ(C,i ⁻¹ᵁ U)} {P Q : Module.Basis Bool Γ(C,i ⁻¹ᵁ U) W}
    [Algebra L K]
    (π : J ⟶ Y) (G : IsPullback π (J ↘ Spec (.of K)) (Y ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L K))))
    {D' N M' : InvertibleSheaf Y} (R : EPI.ExtRow D'.obj N.obj) [R.E.IsQuasicoherent]
    {l₀ : LineFrame D'.obj (g ⁻¹ᵁ U)}
    (D : RelativeFrame g i V U t.r.n)
    (h : Diagonal A B (orderDegree t E))
    (r : ScaledBasis ρ j A (markedFrame t D.closed P Q) φ
      (fun k => (c:Γ(C,i ⁻¹ᵁ U)) * φ (EPI.Moment.Line.clear t.a t.P z₀ k.val)))
    (h₀ : φ Polynomial.X ∈ (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩)
    (hd : Q.repr (P true - P false) true ∈ ((σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩)^3)
    (δ : D'.obj ⊗ N.obj ≅ M'.obj) (T : InvertibleSheaf Y)
    (d₁ : Pair R.E (g ⁻¹ᵁ U)) (v : Adapted R.i R.p l₀ d₁)
    (l : LineFrame T.obj (g ⁻¹ᵁ U))
    (iso : (Scheme.Modules.pullback g).obj V ≅ symPow R.E t.r.n ⊗ T.obj)
    (e : D.generic = binaryFrame D.gen d₁ l iso)
    (hm : (lineOn π M').obj ≅ M₀.obj) (htw : (lineOn π T).obj ≅ L₀.obj)
    (mark : (σ.ker.comap g).comap π = H)

set_option maxRecDepth 5500 in
theorem SmoothFamily.gives_pole [Infinite k] [IsSeparated (J ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (J ↘ Spec (.of K))] (y : SmoothFamily K M₀ H L₀ t z₀ E) :
    ∃ (q₀ : SpecOf K ⟶ J) (q₁ : q₀.ker.IsEffectiveCartier),
      q₀ ≫ (J ↘ Spec (.of K)) = 𝟙 _ ∧ SingleFamily K M₀ H L₀ (withPole q₁) t z₀ E := by
  cases y with
  | @of_chart X₁ Y₁ C₁ U₁ V₁ g i _ _ _ _ _ _ _ _ _ _ a b σ sσ inside _
      Z _ ν _ M O O' ρ _ j A₁ B₁ _ _ _ _ a₀ a₁ φ c W P Q _ π G _ _ _ R _ _ D h r h₀ hd δ T d₁ v l iso e hm htw mark =>
    have : IsAffine U₁.toScheme := D.aff
    obtain ⟨hx,he⟩ := section_parameter a sσ inside D.sp a₀ r.parameter h₀
    obtain ⟨U',J₀,q,cq,q₀,q₁,_,u,o,hq₀,hq,v₀,v₁,_,⟨lQ⟩,⟨qsp⟩,⟨qge⟩⟩ :=
      h.choose_pole a b G sσ inside D.sp he r.parameter a₀ a₁
    obtain ⟨cart,F,mF,oF,x,ht⟩ := principal_mark sσ inside o
    let η : F.val ⟶ U₁ := homOfLE (mF.trans u)
    have : IsAffineHom i := MorphismProperty.of_isPullback a.flip inferInstance
    have : IsAffineHom g := MorphismProperty.of_isPullback b.flip inferInstance
    obtain ⟨D₂,_,gy,sy⟩ := D.subopen η F.property (F.property.preimage g) (F.property.preimage i)
    obtain ⟨d₂,v₂,e₂⟩ := D.generic_subchart D₂ η gy v l iso e
    obtain ⟨W₂,P₂,Q₂,c₂,hd₂,r₂⟩ :=
      r.smaller_mark (subchart i η) D.sp D₂.sp sy (σ.ker.comap i) hd
    obtain ⟨dom,hx₁,hu₁,he₁⟩ := mark_subchart a sσ ν η oF D.sp D₂.sp hx he
    have : Nonempty (O ⊓ O' : Z.Opens) :=
      ⟨⟨q (IsLocalRing.closedPoint k),v₀ (Set.mem_univ _),v₁ (Set.mem_univ _)⟩⟩
    have : IsClosedImmersion q := q.isClosedImmersion_of_comp_eq_id hq
    have bij := functions_on_iso ν (i.preimage_mono η.le)
    exact ⟨q₀,q₁,hq₀,.of_point a b sσ oF cart π G R D₂ ht h r₂ hx₁ hu₁ he₁ hd₂ δ T
      d₂ v₂ (l.restrict (subchart g η)) iso e₂ hm htw mark bij a₀ a₁ hq cq v₀ v₁ J₀
      (lQ.restrict (homOfLE mF)) qsp qge⟩
end

section
/-! For the smooth genus-two fast curve it suffices to build the lower comparison. The two tests use its same marked degeneration and same chosen order. -/
variable {j n : ℕ} {t : EPI.Moment.Rotation.Model j n}

def MarkedRows.smoothFamily (A : MarkedRows v f s) {j n : ℕ}
    (t : EPI.Moment.Rotation.Model j n) : Prop :=
  ∃ (k : Type u) (_ : Field k) (_ : CharZero k) (z : Fin 3 → k),
    (∀ i, z i ≠ 0) ∧ SmoothFamily K (conormalBundle A.C.cartier) A.markAtThree
      (A.fastOn (AlgebraicGerm.EqualRay.system j n)) t z
      (pair (AlgebraicGerm.EqualRay.system j n) fast)

theorem MarkedRows.smoothFamily.one (h : A.smoothFamily t) : A.oneFamily t := by
  let _ := A.smoothF
  let _ := Disk.curve_proper A.C
  obtain ⟨k,hk,ch,z,hz,b⟩ := h
  obtain ⟨q,c,hq,r⟩ := b.gives_pole
  exact ⟨q,c,hq,k,hk,ch,z,hz,r⟩

open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.GeometricNef
attribute [local instance] baseLaurent geometricAlgebraic
variable {v₀ : Ten → Geometric K × Geometric K} {f₀ s₀ : Bin (Geometric K)}
    {A₀ : MarkedRows v₀ f₀ s₀}

theorem tested_from_smooth_family
    (h : ∀ d n : ℕ, 8208 ≤ n → EPI.Tail.Strip d n →
      ∃ t : EPI.Moment.Rotation.Model d n, Selected v₀ d n t ∧ A₀.smoothFamily t) :
    AlgebraicGerm.EqualRay.Tested A₀ := by
  apply tested_from_one_family
  intro d n j b
  obtain ⟨t,u,w⟩ := h d n j b
  exact ⟨t,u,w.one⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
