import EPIPaperICommonCoarsePairedChainTargets
import EPIPaperICommonCoarseRankTwoAtTheArc

/-! I, §7.5. Test two matrices on each node to obtain the four complete branch bounds in all symmetric columns. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. Check a single rank-two matrix in a specified parameter. -/
open IsLocalRing Specialization Plumbing Descent EPI.Incidence.Coble.TwistedNode
variable {K : Type u} [Field K] {m : ℕ} {ξ : K} {ι : Type}
attribute [local instance] weightModule
open FirstRank (CompletedNode)
variable {k : ℕ} (i : Y ⟶ X) {π : X ⟶ Spec (.of (PowerSeries K))} {b : Y ⟶ Spec (.of K)}
  [IsClosedImmersion i] {y : Y}
  (M : X.Modules) (F : Fin (k+1) → X.Modules)
  {p q : formalRing (X.presheaf.stalk (i y))}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  (t : Completion.PairedAt y v w) (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  (h : IsPrimitiveRoot ξ m) (c : Fin (k+1) → ℤ)
open CategoryTheory.Limits Overlap
variable {M F} (a : IsoOn M (∏ᶜ F) U) {l : ∀ j, Chart s h (F j) (c j)}

open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {D : FourPoint ρ o b}
open Pole
variable {i a} {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
    {B : ∀ j, OnFibre i (F j) D.O}
    {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1))}

/-- This is the only rank-two test imposed at an end. It is expressed
in the ordinary section ring and the chosen parameter. -/
def MatrixAt (B : ∀ j, OnFibre i (F j) D.O) (a : IsoOn M (∏ᶜ F) U)
    (G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1)))
    (A : Coordinate.Chart D) (φ : Polynomial K →+* LaurentSeries K) (hm : m ≠ 0)
    (a₀ a₁ u v₀ : ℤ) : Prop :=
  ∀ {β : Γ(Y,i ⁻¹ᵁ U) →+* PowerSeries K} (r : Coordinate.ChartOverlap A β φ),
    ∃ p q : Two Γ(Y,r.W), OrdinaryChange B a r.j.le r.k.le G p ∧
      Function.LeftInverse q p ∧ IntegralPair
        (normalized (extendPair ((ramify K hm).comp r.γ) p) a₀ a₁ u v₀)
end

section
/-! I, §7.5. On both branches the same frame works, with the order reversed across the node. -/
open IsLocalRing Specialization Plumbing Descent EPI.Incidence.Coble.TwistedNode
variable {K : Type u} [Field K] {m : ℕ} {ξ : K} {ι : Type}
attribute [local instance] weightModule
open FirstRank (CompletedNode)
variable {k : ℕ} (i : Y ⟶ X) {π : X ⟶ Spec (.of (PowerSeries K))} {b : Y ⟶ Spec (.of K)}
  [IsClosedImmersion i] {y : Y}
  (M : X.Modules) (F : Fin (k+1) → X.Modules)
  {p q : formalRing (X.presheaf.stalk (i y))}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  (t : Completion.PairedAt y v w) (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  (h : IsPrimitiveRoot ξ m) (c : Fin (k+1) → ℤ)
open CategoryTheory.Limits Overlap
variable {M F} (a : IsoOn M (∏ᶜ F) U) {l : ∀ j, Chart s h (F j) (c j)}

open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {D : FourPoint ρ o b}
open Pole
variable {i a} {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
    {B : ∀ j, OnFibre i (F j) D.O}
    {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1))}
variable {t s h} {d e z x₀ x₁ : ℤ × ℤ} {l₀ l₁ : ℕ → ℤ}
    (R : OrderedColumns i t s h a B d e z)
    {ψ : Polynomial K →+* LaurentSeries K}

theorem OrderedColumns.align_pair [∀ j, (F j).IsQuasicoherent] (u : IsAffineOpen U)
    (r : Coordinate.ChartOverlap A
      (R.record.node.coarse (N:=i ⁻¹ᵁ U) R.record.point 0) φ)
    (w : Coordinate.ChartOverlap A
      (R.record.node.coarse (N:=i ⁻¹ᵁ U) R.record.point 1) ψ)
    (g : PairedTarget k m x₀ x₁ z l₀ l₁)
    (p₀ : MatrixAt B a G A φ s.nz x₀.1 x₁.1 d.1 e.1)
    (p₁ : MatrixAt B a G A ψ s.nz x₁.2 x₀.2 d.2 e.2) :
    let T := columnNode h s.nz (fun j : Fin (k+1) => l₀ j.val)
    Nonempty (Aligns R.record.node T (N:=i ⁻¹ᵁ U) R.record.point 0 r.j r.k G l₀) ∧
    Nonempty (Aligns R.record.node T (N:=i ⁻¹ᵁ U) R.record.point 1 w.j w.k G l₁) := by
  intro T
  constructor
  · obtain ⟨p,q,f,hq,o⟩ := p₀ r
    exact R.record.align_at (δ:=Equiv.refl _) (z:=z.1) r B f q hq u o
      (R.on_side r u) g.left (fun _ => (residue_value h s.nz _).symm)
  obtain ⟨p,q,f,hq,o⟩ := p₁ w
  exact R.record.align_at (δ:=Fin.revPerm) (z:=z.2) w B f q hq u o
    (R.on_side w u) g.right (g.opposite h s.nz)
end

section
/-! I, §7.5. The two punctured charts are obtained from the true normalization arcs. -/
open IsLocalRing Specialization Plumbing Descent EPI.Incidence.Coble.TwistedNode
variable {K : Type u} [Field K] {m : ℕ} {ξ : K} {ι : Type}
attribute [local instance] weightModule
open FirstRank (CompletedNode)
variable {k : ℕ} (i : Y ⟶ X) {π : X ⟶ Spec (.of (PowerSeries K))} {b : Y ⟶ Spec (.of K)}
  [IsClosedImmersion i] {y : Y}
  (M : X.Modules) (F : Fin (k+1) → X.Modules)
  {p q : formalRing (X.presheaf.stalk (i y))}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  (t : Completion.PairedAt y v w) (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  (h : IsPrimitiveRoot ξ m) (c : Fin (k+1) → ℤ)
open CategoryTheory.Limits Overlap
variable {M F} (a : IsoOn M (∏ᶜ F) U) {l : ∀ j, Chart s h (F j) (c j)}

open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {D : FourPoint ρ o b}
open Pole
variable {i a} {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
    {B : ∀ j, OnFibre i (F j) D.O}
    {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1))}
variable {t s h} {d e z x₀ x₁ : ℤ × ℤ} {l₀ l₁ : ℕ → ℤ}
    (R : OrderedColumns i t s h a B d e z)
    {ψ : Polynomial K →+* LaurentSeries K}
open Coordinate (ChartOverlap genericArc chart_overlap)

def PairedMatrices (B : ∀ j, OnFibre i (F j) D.O) (a : IsoOn M (∏ᶜ F) U)
    (G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1)))
    (A : Coordinate.Chart D) (φ ψ : Polynomial K →+* LaurentSeries K)
    (hm : m ≠ 0) (x₀ x₁ d e : ℤ × ℤ) : Prop :=
  MatrixAt B a G A φ hm x₀.1 x₁.1 d.1 e.1 ∧ MatrixAt B a G A ψ hm x₁.2 x₀.2 d.2 e.2

theorem OrderedColumns.at_arcs [∀ j, (F j).IsQuasicoherent] (u : IsAffineOpen U)
    (i₀ : Function.Injective φ)
    (e₀ : genericArc v = Spec.map (CommRingCat.ofHom φ) ≫ A.j ≫ D.ν)
    (i₁ : Function.Injective ψ)
    (e₁ : genericArc w = Spec.map (CommRingCat.ofHom ψ) ≫ A.j ≫ D.ν)
    (g : PairedTarget k m x₀ x₁ z l₀ l₁)
    (p : PairedMatrices B a G A φ ψ s.nz x₀ x₁ d e) :
    let T := columnNode h s.nz (fun j : Fin (k+1) => l₀ j.val)
    ∃ (r : ChartOverlap A (R.record.node.coarse (N:=i ⁻¹ᵁ U) R.record.point 0) φ)
      (f : ChartOverlap A (R.record.node.coarse (N:=i ⁻¹ᵁ U) R.record.point 1) ψ),
      Nonempty (Aligns R.record.node T (N:=i ⁻¹ᵁ U) R.record.point 0 r.j r.k G l₀) ∧
      Nonempty (Aligns R.record.node T (N:=i ⁻¹ᵁ U) R.record.point 1 f.j f.k G l₁) := by
  intro T
  obtain ⟨c,c'⟩ := reads_pair t R.record.axes
  have j := u.preimage i
  obtain ⟨h₀,r₀⟩ := c (N:=i ⁻¹ᵁ U) R.record.point
  obtain ⟨h₁,r₁⟩ := c' (N:=i ⁻¹ᵁ U) R.record.point
  have w₀ : Nonempty (ChartOverlap A
      (R.record.node.coarse (N:=i ⁻¹ᵁ U) R.record.point 0) φ) := by
    rw [r₀]
    exact chart_overlap j h₀ i₀ e₀
  have w₁ : Nonempty (ChartOverlap A
      (R.record.node.coarse (N:=i ⁻¹ᵁ U) R.record.point 1) ψ) := by
    rw [r₁]
    exact chart_overlap j h₁ i₁ e₁
  exact ⟨w₀.some,w₁.some,R.align_pair u w₀.some w₁.some g p.1 p.2⟩
end

section
/-! I, §7.5. The four integral rank-two matrices give all ends of the vector rank bound. -/
open IsLocalRing Specialization Plumbing Descent EPI.Incidence.Coble.TwistedNode
variable {K : Type u} [Field K] {m : ℕ} {ξ : K} {ι : Type}
attribute [local instance] weightModule
open FirstRank (CompletedNode)
variable {k : ℕ} (i : Y ⟶ X) {π : X ⟶ Spec (.of (PowerSeries K))} {b : Y ⟶ Spec (.of K)}
  [IsClosedImmersion i] {y : Y}
  (M : X.Modules) (F : Fin (k+1) → X.Modules)
  {p q : formalRing (X.presheaf.stalk (i y))}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  (t : Completion.PairedAt y v w) (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  (h : IsPrimitiveRoot ξ m) (c : Fin (k+1) → ℤ)
open CategoryTheory.Limits Overlap
variable {M F} (a : IsoOn M (∏ᶜ F) U) {l : ∀ j, Chart s h (F j) (c j)}

open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {D : FourPoint ρ o b}
open Pole
variable {i a} {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
    {B : ∀ j, OnFibre i (F j) D.O}
    {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1))}
open FirstRank
open Coordinate (taylorMap taylor_inj reciprocal_relation)
open Coordinate.Reciprocal (longPoint shortPoint)
variable {m' : ℕ} {η : K}
    {p₀ q₀ : formalRing (X.presheaf.stalk (i (longPoint D)))}
    {p₁ q₁ : formalRing (X.presheaf.stalk (i (shortPoint D)))}
    [IsSeparated ρ] [IsSeparated b] (A₀ : Coordinate.Reciprocal D)
    {s₀ : Uniformization (localBase π (i (longPoint D)))
      (specializeAt i A₀.longPair) p₀ q₀ m}
    {s₁ : Uniformization (localBase π (i (shortPoint D)))
      (specializeAt i A₀.shortPair) p₁ q₁ m'}
    {h : IsPrimitiveRoot ξ m} {h' : IsPrimitiveRoot η m'}
    {d e z x₀ x₁ d' e' z' y₀ y₁ : ℤ × ℤ}
    {H : Branches} {E : ℤ}

theorem four_matrices [∀ j, (F j).IsQuasicoherent]
    [((Scheme.Modules.pullback i).obj M).IsQuasicoherent] (u : IsAffineOpen U)
    (L : OrderedColumns i A₀.longPair s₀ h a B d e z)
    (S : OrderedColumns i A₀.shortPair s₁ h' a B d' e' z')
    (ι₀ : m = H.index 0 ∧ m = H.index 1 ∧ m' = H.index 2)
    (l : PairedTarget k m x₀ x₁ z (H.left 0) (H.left 1))
    (f : PairedTarget k m' y₀ y₁ z' (H.left 2) (fun j => H.index 2 * E + H.last j))
    (p : PairedMatrices B a G A₀.toChart (taylorMap (A₀.z 0)) (taylorMap (A₀.z 1))
      s₀.nz x₀ x₁ d e)
    (q : PairedMatrices B a G A₀.toChart (taylorMap (A₀.z 2)) (reverseMap K one_ne_zero)
      s₁.nz y₀ y₁ d' e') :
    Nonempty (FourEnds G A₀.α H E) := by
  obtain ⟨r₀,r₁,⟨a₀⟩,⟨a₁⟩⟩ := L.at_arcs u
    (taylor_inj _) (A₀.branch_generic 0) (taylor_inj _) (A₀.branch_generic 1) l p
  obtain ⟨r₂,r₃,⟨a₂⟩,⟨a₃⟩⟩ := S.at_arcs u
    (taylor_inj _) (A₀.branch_generic 2) (reciprocal_relation K).other A₀.last_generic f q
  exact aligned_ends (r₀:=r₀) (r₁:=r₁) (r₂:=r₂) (r₃:=r₃)
    L.record.index S.record.index l.free f.free ι₀ a₀ a₁ a₂ a₃
end

end
end EPI.FastChain.Coarse
