import EPIPaperICommonCoarseFarNode

/-! I, §7.5. Corrected power charts at either node, with both evaluations of every closed section. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. Completed coordinates and signed characters on all corrected powers. -/
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
    {f : formalRing (X.presheaf.stalk x) →+* SpecialChart K}
    {p q : formalRing (X.presheaf.stalk x)} {m j : ℕ} {ξ : K}
    (s : Uniformization (localBase π x) f p q m) (h : IsPrimitiveRoot ξ m)
    {a b : ℤ}
attribute [local instance] weightModule

open Overlap
variable [IsLocallyNoetherian X] [M.IsFinitePresentation] [N.IsFinitePresentation]

def powerChart (l : Chart s h M a) (r : Chart s h N b) :
    ∀ d : ℕ, Chart s h (repeated M N d) (d*a+b)
  | 0 => reindex s h (by simp) r
  | d+1 =>
    let _ := repeated_finite (M:=M) (N:=N) d
    reindex s h (by push_cast; ring) (productChart s h l (powerChart l r d))

def columnWeight (a b e : ℤ) (d : ℕ) (j : Fin (d+1)) :=
  (↑(d-j.val) : ℤ) * a + (j.val*b + e)

def powerColumn [P.IsFinitePresentation] {e : ℤ} (l : Chart s h M a)
    (r : Chart s h N b) (t : Chart s h P e) (d : ℕ) (j : Fin (d+1)) :
    Chart s h (columns M N P d j) (columnWeight a b e d j) :=
  let _ := repeated_finite (M:=N) (N:=P) j.val
  powerChart s h l (powerChart s h r t j.val) (d-j.val)
end

section
/-! I, §7.5. The actual readout on a mixed-character node of the marked complement. -/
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

/-- The far-side readout, retaining the chosen chart on each corrected
column, the centre and the coverage of arbitrary sections. -/
structure ColumnRead (a : IsoOn M (∏ᶜ F) U) (l : ∀ j, Chart s h (F j) (c j)) where
  point : i y ∈ U
  node : CompletedNode K ((Scheme.Modules.pullback i).obj M) y k
  axes : node.e = t.equiv
  frame : node.s = columnNode h s.nz c
  read : ∀ z : Γ((Scheme.Modules.pullback i).obj M,i ⁻¹ᵁ U), ∃ g : ∀ j, Γ(F j,U), ∀ j,
    components (pulled i F) _ ((pullMany i a).app le_rfl z) j =
      i.pullbackSections (F j) U (g j) ∧
    (node.complete (N:=i ⁻¹ᵁ U) point z j).val =
      specialize K (l j (germHat (F j) (i y) point (g j))).val

theorem column_read [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [M.IsFinitePresentation] [∀ j, (F j).IsFinitePresentation]
    (sq : IsPullback i b π (Completion.center K)) (hy : i y ∈ U) (u : IsAffineOpen U)
    (a : IsoOn M (∏ᶜ F) U) (l : ∀ j, Chart s h (F j) (c j)) :
    Nonempty (ColumnRead i M F t s h c a l) := by
  obtain ⟨d,z,g,r⟩ := completed_far i M F t s h c sq hy u a l
  exact ⟨⟨hy,d,z,g,r⟩⟩
end

section
/-! I, §7.5. Compatibility with every choice of total column charts, and evaluation on each branch. -/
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

def AcceptsCharts : Prop :=
  ∀ (c : Fin (k+1) → ℤ) (l : ∀ j, Chart s h (F j) (c j)),
    Nonempty (ColumnRead i M F t s h c a l)

theorem accepts [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [M.IsFinitePresentation] [∀ j, (F j).IsFinitePresentation]
    (sq : IsPullback i b π (Completion.center K)) (hy : i y ∈ U) (u : IsAffineOpen U) :
    AcceptsCharts i t s h a :=
  fun _ _ => column_read _ _ _ _ _ _ _ sq hy u _ _

variable {i h t s a c} (d : ColumnRead i M F t s h c a l)

theorem ColumnRead.index : d.node.s.m = m := by rw [d.frame]; rfl

theorem ColumnRead.handle (z : Γ((Scheme.Modules.pullback i).obj M,i ⁻¹ᵁ U)) (b : Fin 2) :
    ∃ g : ∀ j, Γ(F j,U), ∀ j,
      components (pulled i F) _ ((pullMany i a).app le_rfl z) j =
        i.pullbackSections (F j) U (g j) ∧
      d.node.atEnd (N:=i ⁻¹ᵁ U) d.point b j z =
        nodeBranch K b (specialize K (l j (germHat (F j) (i y) d.point (g j))).val) := by
  obtain ⟨g,v⟩ := d.read z
  exact ⟨g,fun j => ⟨(v j).1,congrArg (nodeBranch K b) (v j).2⟩⟩
end

end
end EPI.FastChain.Coarse
