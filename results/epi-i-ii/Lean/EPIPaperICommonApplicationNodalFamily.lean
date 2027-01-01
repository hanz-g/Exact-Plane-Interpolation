import EPIPaperICommonApplicationOneSmoothFamily
import EPIPaperICommonSpecializationNodalInjections

/-! I, §§7–8. The marked family and two nodal tests imply both ranks for every selected class in the remaining strip. -/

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
/-! I, §7.5. On a proper nodal degeneration the chart test and local comparisons at the two nodes imply both global monomorphisms. -/
open EPI.FastChain.LineCover TauCeti TauCeti.AlgebraicGeometry
open CategoryTheory Opposite
attribute [local instance] openAlgebra
variable {J : Scheme.{u}} [J.Over (Spec (.of K))]
    {H : J.IdealSheafData} {M₀ L₀ : InvertibleSheaf J}
    {k : Type u} [Field k] {z₀ : Fin 3 → k} {E : ℤ}
    {d₀ n : ℕ} {t : EPI.Moment.Rotation.Model d₀ n}
open EPI.FastChain.Specialization

set_option maxRecDepth 5500 in
inductive NodalFamily (K : Type u) [Field K] {J : Scheme.{u}} [J.Over (Spec (.of K))]
    (M₀ : InvertibleSheaf J) (H : J.IdealSheafData) (L₀ : InvertibleSheaf J)
    {d₀ n : ℕ} (t : EPI.Moment.Rotation.Model d₀ n) {k : Type u} [Field k]
    (z₀ : Fin 3 → k) (E : ℤ) : Prop where
  | of_nodes {X Y C : Scheme.{u}} {U : X.Opens} {V : X.Modules}
    {g : Y ⟶ X} {i : C ⟶ X}
    [X.Over (Spec (.of (PowerSeries k)))]
    [C.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of (PowerSeries k)))]
    [V.IsFinitePresentation]
    [IsIntegral C]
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
    [M.IsQuasicoherent] [QuasiCompact ν] [QuasiSeparated ν]
    {j : ν ⁻¹ᵁ (i ⁻¹ᵁ U) ⟶ O} {A : AffineFrame k (Fin t.a) M O}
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
    (q : Fin 2 → (Spec (.of k) ⟶ C))
    (tq : ∀ i, q i ≫ (C ↘ Spec (.of k)) = 𝟙 _)
    (w : ∀ b, NodeAt ((Scheme.Modules.pullback i).obj V) (q b (IsLocalRing.closedPoint k)) k)
    (t₀ : ∀ x, (∀ b, x ≠ q b (IsLocalRing.closedPoint k)) →
      Module.IsTorsionFree (C.presheaf.stalk x) (((Scheme.Modules.pullback i).obj V).presheaf.stalk x))

set_option maxRecDepth 5500 in
theorem NodalFamily.smooth (y : NodalFamily K M₀ H L₀ t z₀ E) :
    SmoothFamily K M₀ H L₀ t z₀ E := by
  cases y with
  | @of_nodes X₁ Y₁ C₁ U₁ V₁ g i _ _ _ _ _ _ _ _ _ _ a b σ sσ inside _
      Z _ ν _ M O O' ρ _ _ _ j A₁ B₁ _ _ _ _ a₀ a₁ φ c W P Q _ π G _ _ _ R _ _ D h r h₀ hd δ T d₁ v l iso e hm htw mark q tq w t₀ =>
    obtain ⟨_,_⟩ := two_nodes_mono a sσ inside D.aff D.frame r a₀ D.sp q tq w t₀
    exact .of_chart a b sσ inside a₀ a₁ π G R D h r h₀ hd δ T d₁ v l iso e hm htw mark
end

section
/-! I, §§7–8. One framed nodal sheaf per selected class is sufficient for the whole remaining strip. -/
variable {j n : ℕ} {t : EPI.Moment.Rotation.Model j n}

def MarkedRows.nodalFamily (A : MarkedRows v f s) {j n : ℕ}
    (t : EPI.Moment.Rotation.Model j n) : Prop :=
  ∃ (k : Type u) (_ : Field k) (_ : CharZero k) (z : Fin 3 → k),
    (∀ i, z i ≠ 0) ∧ NodalFamily K (conormalBundle A.C.cartier) A.markAtThree
      (A.fastOn (AlgebraicGerm.EqualRay.system j n)) t z
      (pair (AlgebraicGerm.EqualRay.system j n) fast)

theorem MarkedRows.nodalFamily.one (h : A.nodalFamily t) : A.oneFamily t := by
  let _ := A.smoothF
  let _ := Disk.curve_proper A.C
  obtain ⟨k,hk,ch,z,hz,b⟩ := h
  obtain ⟨q,c,hq,r⟩ := b.smooth.gives_pole
  exact ⟨q,c,hq,k,hk,ch,z,hz,r⟩

open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.GeometricNef
attribute [local instance] baseLaurent geometricAlgebraic
variable {v₀ : Ten → Geometric K × Geometric K} {f₀ s₀ : Bin (Geometric K)}
    {A₀ : MarkedRows v₀ f₀ s₀}

theorem tested_from_nodal_family
    (h : ∀ d n : ℕ, 8208 ≤ n → EPI.Tail.Strip d n →
      ∃ t : EPI.Moment.Rotation.Model d n, Selected v₀ d n t ∧ A₀.nodalFamily t) :
    AlgebraicGerm.EqualRay.Tested A₀ := by
  apply tested_from_one_family
  intro d n j b
  obtain ⟨t,u,w⟩ := h d n j b
  exact ⟨t,u,w.one⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
