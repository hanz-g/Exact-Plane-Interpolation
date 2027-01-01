import EPIPaperICommonCoarsePermutedColumns

/-! I, §7.5. Descend a single ordinary binary change and its four signed bounds to the actual comparison used by the rank test. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false

section
/-! I, §7.5. Compare all cleared vectors after a single rank-two substitution in ordinary coordinates. -/
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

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
variable {i h t s a c} (d : ColumnRead i M F t s h c a l)
    {T J : Y.Opens} (B : ∀ j, OnFibre i (F j) T)
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink baseMap)
variable {t₀ : Fin (k+1) → ℤ}
  (r : Branch i T U s) {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) T (Fin (k+1))}
  {δ : Equiv.Perm (Fin (k+1))} {l₀ : ℕ → ℤ}

/-- The comparison needed on ordinary vectors does not refer to any
completed module. -/
def ReadsBasis (r : Branch i T U s) (B : ∀ j, OnFibre i (F j) T) (a : IsoOn M (∏ᶜ F) U)
    (G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) T (Fin (k+1)))
    (p : Two (LaurentSeries K)) : Prop :=
  ∀ j, act p k (fun i => r.γ (farRow B a r.near r.far
    (shrink _ (homOfLE r.near) (G j)) i)) = Pi.single j 1

theorem ColumnRead.vector_value {p₀ : Two (LaurentSeries K)}
    (g : ReadsBasis r B a G p₀)
    (β : ∀ z, r.γ (baseMap (homOfLE r.far) z) =
      seriesIn K (d.node.branch (N:=i ⁻¹ᵁ U) d.point r.side z))
    {w : Fin (k+1) → LaurentSeries K} (o : ∀ j, r.Compares (B j) (l j) (w j))
    (hw : ∀ j, w j ≠ 0) (δ : Equiv.Perm (Fin (k+1))) (l₀ : ℕ → ℤ)
    (j : Fin (k+1)) (b₀ : Γ(Y,i ⁻¹ᵁ U)) (z : Γ((Scheme.Modules.pullback i).obj M,i ⁻¹ᵁ U))
    (e : shrink _ (homOfLE r.far) z = baseMap (homOfLE r.far) b₀ • shrink _ (homOfLE r.near) (G j))
    (q : Fin (k+1)) :
    transitionMap p₀ w (fun i => l₀ i.val) δ
      (fun t => seriesIn K (d.node.atEnd (N:=i ⁻¹ᵁ U) d.point r.side t z)) (δ q) =
    seriesIn K (d.node.branch (N:=i ⁻¹ᵁ U) d.point r.side b₀) *
      (if j = q then seriesIn K PowerSeries.X ^ l₀ q.val else 0) := by
  rw [← β]
  exact transition_vector (p:=p₀) (l:=fun i => l₀ i.val) (δ:=δ) hw (r.γ (baseMap (homOfLE r.far) b₀)) (d.cleared_formula B r o z (G j) _ e) j (g j) q
end

section
/-! I, §7.5. Reduction of the full completed comparison to the integral rank-two change in the actual family. -/
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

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
variable {i h t s a c} (d : ColumnRead i M F t s h c a l)
    {T J : Y.Opens} (B : ∀ j, OnFibre i (F j) T)
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink baseMap)
variable {t₀ : Fin (k+1) → ℤ}
  (r : Branch i T U s) {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) T (Fin (k+1))}
  {δ : Equiv.Perm (Fin (k+1))} {l₀ : ℕ → ℤ}

/-- In the given family, one integral matrix on the rank-two overlap
suffices for all the vector identities of the rank test. -/
theorem ColumnRead.align [∀ j, (F j).IsQuasicoherent]
    (fixed : r.Fixed h)
    (β : ∀ z, r.γ (baseMap (homOfLE r.far) z) =
      seriesIn K (d.node.branch (N:=i ⁻¹ᵁ U) d.point r.side z))
    {p₀ : Two (LaurentSeries K)} {a₀ a₁ u v₀ z : ℤ}
    (g : ReadsBasis r B a G p₀)
    (p₁ : Two (LaurentSeries K)) (inj : Function.LeftInverse p₁ p₀)
    (fixp : ∀ j i, rotate (cycle_ne h s.nz r.side) (p₀ (std _ j) i) = p₀ (std _ j) i)
    (q : IntegralPair (normalized p₀ a₀ a₁ u v₀))
    (o : ∀ j, r.Order (B j) (l j) (columnWeight u v₀ z k j))
    (targets : ∀ j : Fin (k+1), l₀ j.val = columnWeight a₀ a₁ z k j)
    (chars : ∀ j : Fin (k+1), cyclicScalars ξ r.side ^ l₀ j.val = ξ ^ residue m (t₀ (δ j))) :
    Nonempty (Aligns d.node (columnNode h s.nz t₀) (N:=i ⁻¹ᵁ U) d.point r.side
      (homOfLE r.near) (homOfLE r.far) G l₀) := by
  choose w hw o' using o
  have n : ∀ j, w j ≠ 0 := fun j => (hw j).ne
  refine ⟨⟨δ,transitionMap p₀ w (fun j => l₀ j.val) δ,
    transition_injective (act_left p₀ p₁ inj k).injective n,?_,
    d.vector_value B r g β o' n δ l₀⟩⟩
  rw [d.frame]
  exact transition_value h s.nz r.side q hw (fun j => (o' j).character fixed) fixp targets chars
end

section
/-! I, §7.5. Extend rank-two coordinates through the actual overlap evaluation. -/
universe u
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
variable {R S V W : Type u} [CommRing R] [CommRing S] {d : ℕ}

variable {p q : Two R}

def extendPair (φ : R →+* S) (p : Two R) : Two S :=
  ofColumns fun i j => φ (p (std R i) j)

theorem extendPair_std (φ : R →+* S) (p : Two R) (i : Bool) :
    extendPair φ p (std S i) = φ ∘ p (std R i) :=
  ofColumns_std _ _

theorem extendPair_comm (φ : R →+* S) (p : Two R) (x : Bool → R) :
    extendPair φ p (φ ∘ x) = φ ∘ p x := by
  have e : (extendPair φ p).comp (pushPair φ) = (pushPair φ).comp p := by
    apply (std R).ext
    intro i
    rw [LinearMap.comp_apply,pushPair_std,extendPair_std]
    rfl
  exact DFunLike.congr_fun e x

theorem extendPair_left (φ : R →+* S) (h : Function.LeftInverse q p) :
    Function.LeftInverse (extendPair φ q) (extendPair φ p) := by
  have e : (extendPair φ q).comp (extendPair φ p) = LinearMap.id := by
    apply (std S).ext
    intro i
    rw [LinearMap.comp_apply,extendPair_std,extendPair_comm,h _,LinearMap.id_apply]
    exact pushPair_std φ i
  exact fun x => DFunLike.congr_fun e x

theorem act_over (φ : R →+* S) (p : Two R) (x : Fin (d+1) → R) :
    act (extendPair φ p) d (φ ∘ x) = φ ∘ act p d x :=
  act_map _ _ _ (fun i j => congrFun (extendPair_std φ p i).symm j) x
end

section
/-! I, §7.5. Read the ordinary change before specializing functions to a Laurent field. -/
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}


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
variable {i h t s a c} (d : ColumnRead i M F t s h c a l)
    {T J : Y.Opens} (B : ∀ j, OnFibre i (F j) T)
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink baseMap)
variable {t₀ : Fin (k+1) → ℤ}
  (r : Branch i T U s) {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) T (Fin (k+1))}
  {δ : Equiv.Perm (Fin (k+1))} {l₀ : ℕ → ℤ}

/-- Coordinates of the global basis on any ordinary subopen of
the marked complement. This comparison lives in the ordinary
coordinate ring before choosing a node or an arc. -/
def OrdinaryChange (B : ∀ j, OnFibre i (F j) T) (a : IsoOn M (∏ᶜ F) U)
    (u : J ≤ T) (f : J ≤ i ⁻¹ᵁ U)
    (G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) T (Fin (k+1)))
    (p : Two Γ(Y,J)) : Prop :=
  ∀ j, act p k (farRow B a u f (shrink _ (homOfLE u) (G j))) = Pi.single j 1

theorem OrdinaryChange.read {p₀ : Two Γ(Y,r.W)}
    (e : OrdinaryChange B a r.near r.far G p₀) :
    ReadsBasis r B a G (extendPair r.γ p₀) := by
  intro j
  refine (act_over r.γ p₀ (farRow B a r.near r.far (shrink _ (homOfLE r.near) (G j)))).trans ?_
  rw [e]
  funext i
  simp [Pi.single_apply,apply_ite r.γ]

theorem Branch.Fixed.extend {r : Branch i T U s} (z : r.Fixed h) (p : Two Γ(Y,r.W))
    (j b : Bool) :
    rotate (cycle_ne h s.nz r.side) (extendPair r.γ p (std _ j) b) =
      extendPair r.γ p (std _ j) b := by
  rw [extendPair_std]
  exact z _
end

section
/-! I, §7.5. The comparison on one principal overlap reduced to an ordinary matrix and two row orders. -/
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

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
variable {i h t s a c} (d : ColumnRead i M F t s h c a l)
    {T J : Y.Opens} (B : ∀ j, OnFibre i (F j) T)
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink baseMap)
variable {t₀ : Fin (k+1) → ℤ}
  (r : Branch i T U s) {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) T (Fin (k+1))}
  {δ : Equiv.Perm (Fin (k+1))} {l₀ : ℕ → ℤ}
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ₀ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
  {D : FourPoint ρ₀ o b} {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K} {j₀ : Fin 2}

theorem ColumnRead.align_at [∀ j, (F j).IsQuasicoherent]
    (r : Coordinate.ChartOverlap A (d.node.coarse (N:=i ⁻¹ᵁ U) d.point j₀) φ)
    (B : ∀ j, OnFibre i (F j) D.O)
    {G₀ : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1))}
    {p₀ : Two Γ(Y,r.W)} {a₀ a₁ u v₀ z : ℤ}
    (g : OrdinaryChange B a r.j.le r.k.le G₀ p₀)
    (p₁ : Two Γ(Y,r.W)) (inj : Function.LeftInverse p₁ p₀)
    (u₀ : IsAffineOpen U)
    (q : IntegralPair (normalized (extendPair (on_axis s d.axes u₀ r).γ p₀) a₀ a₁ u v₀))
    (o : ∀ j, (on_axis s d.axes u₀ r).Order (B j) (l j) (columnWeight u v₀ z k j))
    (targets : ∀ j : Fin (k+1), l₀ j.val = columnWeight a₀ a₁ z k j)
    (chars : ∀ j : Fin (k+1), cyclicScalars ξ j₀ ^ l₀ j.val = ξ ^ residue m (t₀ (δ j))) :
    Nonempty (Aligns d.node (columnNode h s.nz t₀) (N:=i ⁻¹ᵁ U) d.point j₀ r.j r.k G₀ l₀) := by
  let a₀ := on_axis s d.axes u₀ r
  have e : a₀.Fixed h := on_axis_fixed s r h d.axes u₀
  exact d.align B a₀ e (on_axis_branch s r d.axes u₀ d.index)
    (OrdinaryChange.read B a₀ g) _ (extendPair_left a₀.γ inj) (e.extend p₀) q o targets chars
end

end
end EPI.FastChain.Coarse
