import EPIPaperICommonCoarseClosedStalkColumns
import EPIPaperICommonCoarseNodeCharts
import EPIPaperICommonFirstRankMarkedNodes
import EPIPaperICommonOverlapCoarsePowers
import EPIPaperICommonOverlapPulledPowerCharts
import EPIPaperIBridgeComparisonClosedCounit

/-! I, §7.5. Mixed completed nodes of the actual closed pullback from corrected columns, with the formula on arbitrary sections of the far chart. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. Simultaneous reduction of all column characters to the nodal fibre. -/
open IsLocalRing Specialization Plumbing Descent EPI.Incidence.Coble.TwistedNode
variable {K : Type u} [Field K] {m : ℕ} {ξ : K} {ι : Type}
attribute [local instance] weightModule

def columnNode (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (c : ι → ℤ) :
    NodeFrame K ι where
  m := m
  ξ := ξ
  h := h
  hm := hm
  R i := residue m (c i)
  D i := if residue m (c i) = 0 then 0 else m - residue m (c i)
  hr i := residue_lt hm _
  hd i := by split <;> omega
  balance i := by
    have := residue_lt hm (c i)
    split
    · rename_i e
      rw [e,add_zero]
      exact dvd_zero _
    rw [Nat.add_sub_of_le this.le]
  left := ⟨Equiv.refl _,fun _ => 1⟩
  right := ⟨Equiv.refl _,fun _ => 1⟩

variable {A : Type u} [CommRing A] {r : PowerSeries K →+* A}
    {f : A →+* SpecialChart K} {p q : A}
    (s : Uniformization r f p q m) (h : IsPrimitiveRoot ξ m) (c : ι → ℤ)
    {L : ι → Type u} [∀ j, AddCommGroup (L j)] [∀ j, Module A (L j)]
    (l : ∀ j, Coordinates s h (L j) (c j))

def readFamily : (∀ j, L j) →ₛₗ[f] (columnNode h s.nz c).LocalSections where
  toFun v j := Descent.restrict s h _ (l j (v j))
  map_add' v w := funext fun j => by
    change Descent.restrict s h _ (l j (v j + w j)) = _ + _
    rw [map_add,map_add]
    rfl
  map_smul' a v := funext fun j => by
    change Descent.restrict s h _ (l j (a • v j)) = f a • Descent.restrict s h _ (l j (v j))
    rw [(l j).map_smul,map_smulₛₗ]

theorem readFamily_zero (v : ∀ j, L j) :
    readFamily s h c l v = 0 ↔ ∃ t, r PowerSeries.X • t = v := by
  have e (j : ι) : readFamily s h c l v j = 0 ↔ ∃ t : L j, r PowerSeries.X • t = v j := by
    change Descent.restrict s h _ (l j (v j)) = 0 ↔ _
    rw [← LinearMap.mem_ker,reduce_kernel,Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top,true_and]
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨(l j).symm t,(l j).injective (by rw [(l j).map_smul,LinearEquiv.apply_symm_apply,ht])⟩
    rintro ⟨t,ht⟩
    exact ⟨l j t,by rw [← (l j).map_smul,ht]⟩
  constructor
  · intro u
    choose z g using fun j => (e j).mp (congrFun u j)
    exact ⟨z,funext g⟩
  rintro ⟨t,g⟩
  exact funext fun j => (e j).mpr ⟨t j,congrFun g j⟩
end

section
/-! I, §7.5. Actual completed nodes, with the reduction formula for every affine lift. -/
open IsLocalRing Specialization Plumbing Descent EPI.Incidence.Coble.TwistedNode
variable {K : Type u} [Field K] {m : ℕ} {ξ : K} {ι : Type}
attribute [local instance] weightModule
open FirstRank (CompletedNode)
variable {k : ℕ} (i : Y ⟶ X) {π : X ⟶ Spec (.of (PowerSeries K))} {b : Y ⟶ Spec (.of K)}
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsClosedImmersion i] {y : Y}
  (M : X.Modules) [M.IsFinitePresentation] (F : Fin (k+1) → X.Modules)
  [∀ j, (F j).IsFinitePresentation] {p q : formalRing (X.presheaf.stalk (i y))}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  (t : Completion.PairedAt y v w) (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  (h : IsPrimitiveRoot ξ m) (c : Fin (k+1) → ℤ)

/-- A completed node of the actual closed pullback. Its restriction to
each column of a lifted section is just the reduction of that column. -/
theorem completed_node (sq : IsPullback i b π (Completion.center K))
    (hy : i y ∈ U) (u : IsAffineOpen U)
    (a : Γ(M,U) ≃ₗ[Γ(X,U)] (∀ j, Γ(F j,U))) (l : ∀ j, Chart s h (F j) (c j)) :
    ∃ d : CompletedNode K ((pullback i).obj M) y k,
      d.e = t.equiv ∧ d.s = columnNode h s.nz c ∧ ∀ z j,
      (d.complete (N:=i ⁻¹ᵁ U) hy (i.pullbackSections M U z) j).val =
        specialize K (l j (germHat (F j) (i y) hy (a z j))).val := by
  obtain ⟨r,e,g⟩ := cut_columns M i y F sq hy u a (ρ:=t.equiv.toRingHom)
    (readFamily s h c l) (readFamily_zero s h c l)
  let d : CompletedNode K ((pullback i).obj M) y k := ⟨t.equiv,columnNode h s.nz c,r,e⟩
  exact ⟨d,rfl,rfl,fun z j => congrArg Subtype.val (congrFun (g z) j)⟩
end

section
/-! I, §7.5. Lift all columns of a closed section simultaneously and read the two branches from that lift. -/
open IsLocalRing Specialization Plumbing Descent EPI.Incidence.Coble.TwistedNode
variable {K : Type u} [Field K] {m : ℕ} {ξ : K} {ι : Type}
attribute [local instance] weightModule
open FirstRank (CompletedNode)
variable {k : ℕ} (i : Y ⟶ X) {π : X ⟶ Spec (.of (PowerSeries K))} {b : Y ⟶ Spec (.of K)}
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsClosedImmersion i] {y : Y}
  (M : X.Modules) [M.IsFinitePresentation] (F : Fin (k+1) → X.Modules)
  [∀ j, (F j).IsFinitePresentation] {p q : formalRing (X.presheaf.stalk (i y))}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  (t : Completion.PairedAt y v w) (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  (h : IsPrimitiveRoot ξ m) (c : Fin (k+1) → ℤ)
open CategoryTheory.Limits Overlap
open EPI.Incidence.Coble.TwoWeights.BridgeComparison (surjective_pull)

/-- Every section of the closed fibre on the far open admits simultaneous
column representatives. They read the actual completed section in the
fixed order. -/
theorem completed_far (sq : IsPullback i b π (Completion.center K))
    (hy : i y ∈ U) (u : IsAffineOpen U)
    (a : IsoOn M (∏ᶜ F) U) (l : ∀ j, Chart s h (F j) (c j)) :
    ∃ d : CompletedNode K ((Scheme.Modules.pullback i).obj M) y k,
      d.e = t.equiv ∧ d.s = columnNode h s.nz c ∧
      ∀ z : Γ((Scheme.Modules.pullback i).obj M,i ⁻¹ᵁ U), ∃ g : ∀ j, Γ(F j,U), ∀ j,
        components (pulled i F) _ ((pullMany i a).app le_rfl z) j =
          i.pullbackSections (F j) U (g j) ∧
        (d.complete (N:=i ⁻¹ᵁ U) hy z j).val =
          specialize K (l j (germHat (F j) (i y) hy (g j))).val := by
  let e := (a.app le_rfl).trans (components F U)
  obtain ⟨d,v₀,w₀,z₀⟩ := completed_node i M F t s h c sq hy u e l
  refine ⟨d,v₀,w₀,fun z => ?_⟩
  obtain ⟨p,rfl⟩ := surjective_pull i M U u z
  refine ⟨e p,fun j => ⟨?_,z₀ p j⟩⟩
  rw [pullMany_apply]
  exact pull_component i (a.app le_rfl p) j
end

end
end EPI.FastChain.Coarse
