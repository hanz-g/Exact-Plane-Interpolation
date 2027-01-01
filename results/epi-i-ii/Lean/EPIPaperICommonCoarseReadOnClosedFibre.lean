import EPIPaperICommonCoarseArcsInTheSameField

/-! I, §7.5. The transition factors for all closed-fibre sections from a single set of signed orders. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. Ordinary coordinates of the columns restricted from the marked complement. -/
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

/-- Coordinates of the chosen overlap on the far side, before any
change to the interpolating basis. -/
def farRow (a : IsoOn M (∏ᶜ F) U) (r : J ≤ T) (q : J ≤ i ⁻¹ᵁ U)
    (z : Γ((Scheme.Modules.pullback i).obj M,J)) (j : Fin (k+1)) : Γ(Y,J) :=
  (B j).coord r (components (pulled i F) J ((pullMany i a).app q z) j)

open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink)

omit [IsClosedImmersion i] in
theorem farRow_lift (a : IsoOn M (∏ᶜ F) U) (r : J ≤ T) (q : J ≤ i ⁻¹ᵁ U)
    (z : Γ((Scheme.Modules.pullback i).obj M,i ⁻¹ᵁ U)) (j : Fin (k+1))
    (g : Γ(F j,U)) (e : components (pulled i F) _ ((pullMany i a).app le_rfl z) j =
      i.pullbackSections (F j) U g) :
    farRow B a r q (shrink _ (homOfLE q) z) j = (B j).value r q g := by
  unfold farRow OnFibre.value
  apply congrArg ((B j).coord r)
  rw [(pullMany i a).natural le_rfl (homOfLE q)]
  exact (component_shrink _ _ _ j).trans (congrArg
    (((Scheme.Modules.pullback i).obj (F j)).presheaf.map (homOfLE q).op) e)
end

section
/-! I, §7.5. A single branch factor for all sections of a corrected column. -/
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
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink)

/-- One factor for each column, valid for *all* sections of the
closed fibre. The lift used in the proof is absent from the result. -/
theorem ColumnRead.on_overlap (r : Branch i T U s) (z₀ : Fin (k+1) → ℤ)
    (o : ∀ j, r.Order (B j) (l j) (z₀ j)) :
    ∃ w : Fin (k+1) → LaurentSeries K, (∀ j, HasOrder (w j) (z₀ j)) ∧
      ∀ z : Γ((Scheme.Modules.pullback i).obj M,i ⁻¹ᵁ U), ∀ j,
      seriesIn K (d.node.atEnd (N:=i ⁻¹ᵁ U) d.point r.side j z) =
        w j * r.γ (farRow B a r.near r.far (shrink _ (homOfLE r.far) z) j) := by
  choose w ow g using o
  refine ⟨w,ow,fun z => ?_⟩
  obtain ⟨f,hf⟩ := d.handle z r.side
  intro j
  rw [(hf j).2,farRow_lift B a r.near r.far z j (f j) (hf j).1]
  exact g j (f j)
end

section
/-! I, §7.5. Read any cleared ordinary vector with the same factors. -/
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
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink)

omit [IsClosedImmersion i] in
theorem farRow_smul (a : IsoOn M (∏ᶜ F) U) (r : J ≤ T) (q : J ≤ i ⁻¹ᵁ U)
    (z : Γ((Scheme.Modules.pullback i).obj M,J)) (j : Fin (k+1)) (c : Γ(Y,J)) :
    farRow B a r q (c • z) j = c * farRow B a r q z j := by
  let f := ((pullMany i a).app q).trans (components (pulled i F) J)
  exact (congrArg ((B j).coord r) (congrFun (f.map_smul c z) j)).trans
    (((B j).coord r).map_smul c (f z j))

theorem ColumnRead.on_vector (r : Branch i T U s) (z₀ : Fin (k+1) → ℤ)
    (o : ∀ j, r.Order (B j) (l j) (z₀ j)) :
    ∃ w : Fin (k+1) → LaurentSeries K, (∀ j, HasOrder (w j) (z₀ j)) ∧
      ∀ (z : Γ((Scheme.Modules.pullback i).obj M,i ⁻¹ᵁ U))
        (f : Γ((Scheme.Modules.pullback i).obj M,T)) (c : Γ(Y,r.W)),
        shrink _ (homOfLE r.far) z = c • shrink _ (homOfLE r.near) f → ∀ j,
        seriesIn K (d.node.atEnd (N:=i ⁻¹ᵁ U) d.point r.side j z) =
          r.γ c * (w j * r.γ (farRow B a r.near r.far (shrink _ (homOfLE r.near) f) j)) := by
  obtain ⟨w,hw,g⟩ := d.on_overlap B r z₀ o
  refine ⟨w,hw,fun z f c e j => ?_⟩
  rw [g,e]
  erw [farRow_smul B a r.near r.far (shrink _ (homOfLE r.near) f) j c,map_mul,mul_left_comm]
end

end
end EPI.FastChain.Coarse
