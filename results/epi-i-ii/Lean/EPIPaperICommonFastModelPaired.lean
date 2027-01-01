import EPIPaperICommonFastModelTreeConstant

/-! I, §7.1. The two paired attachments and schematic dominance of the central line. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}
open TauCeti (tensorPow)
open CategoryTheory.Functor MonoidalCategory
variable (j : Y ⟶ X) {M N : X.Modules} {L : InvertibleSheaf X}

section
/-! I, §7.1. Contracting one tree identifies its two ends. -/
variable {R D : Scheme.{u}} {f : X ⟶ Z} {π : X ⟶ S} {r : R ⟶ X}
    {l : Y ⟶ X} {p q : S ⟶ R}

/-- One path after simultaneous contraction. The kernel equality records the
scheme structure of the two points of attachment. -/
structure Loop (f : X ⟶ Z) (π : X ⟶ S) (r : R ⟶ X)
    (l : Y ⟶ X) (p q : S ⟶ R) : Prop where
  cut : r.ker ⊔ l.ker = (p ≫ r).ker ⊓ (q ≫ r).ker
  constant : l ≫ f = l ≫ π ≫ p ≫ r ≫ f
  pair : p ≫ r ≫ f = q ≫ r ≫ f

theorem loop_of_chart [IsClosedImmersion l]
    (e : r.ker ⊔ l.ker = (p ≫ r).ker ⊓ (q ≫ r).ker)
    (s : p ≫ r ≫ π = 𝟙 _) (t : q ≫ r ≫ π = 𝟙 _)
    (a : Function.Surjective (l ≫ π).appTop)
    {U : Z.Opens} (u : IsAffineOpen U) (b : ∀ x, f (l x) ∈ U) : Loop f π r l p q := by
  have d : l.ker ≤ (p ≫ r).ker ⊓ (q ≫ r).ker := le_sup_right.trans e.le
  let i := IsClosedImmersion.lift l (p ≫ r) (d.trans inf_le_left)
  let j := IsClosedImmersion.lift l (q ≫ r) (d.trans inf_le_right)
  have h : i ≫ l = p ≫ r := IsClosedImmersion.lift_fac _ _ _
  have k : j ≫ l = q ≫ r := IsClosedImmersion.lift_fac _ _ _
  have m := in_affine_chart _ a i (by rw [← Category.assoc,h,Category.assoc,s]) (l ≫ f) u b
  rw [Category.assoc,← Category.assoc i,h,Category.assoc] at m
  refine ⟨e,m,?_⟩
  rw [← Category.assoc q,← k,Category.assoc,m,← Category.assoc j,k,Category.assoc,
    ← Category.assoc r,← Category.assoc q,t,Category.id_comp]
end

section
/-! I, §7.1. The central line schematically dominates the target of a two-chain contraction. -/
variable {R D : Scheme.{u}} {f : X ⟶ Z} {π : X ⟶ S} {r : R ⟶ X}
    {l : Y ⟶ X} {p q : S ⟶ R}

theorem Loop.le (v : Loop f π r l p q) :
    (r ≫ f).ker.comap f ≤ l.ker := by
  rw [le_ker_iff_comap_eq_bot,← comap_comp,v.constant]
  rw [← Category.assoc l,← Category.assoc (l ≫ π),
    comap_comp,((r ≫ f).ker.le_ker_iff_comap_eq_bot _).mp le_rfl,comap_bot]

/-- The semistable source and its two ordered paths. -/
structure Paired (f : X ⟶ Z) (π : X ⟶ S) (ρ : R ⟶ S) where
  root : R ⟶ X
  closed : IsClosedImmersion root
  base : root ≫ π = ρ
  ends : Fin 4 → (S ⟶ R)
  rational : ∀ i, ends i ≫ ρ = 𝟙 _
  separate : Pairwise (fun i j => (ends i).ker ⊔ (ends j).ker = ⊤)
  A : Scheme.{u}
  B : Scheme.{u}
  i : A ⟶ X
  j : B ⟶ X
  ci : IsClosedImmersion i
  cj : IsClosedImmersion j
  cover : root.ker ⊓ (i.ker ⊓ j.ker) = ⊥
  disjoint : i.ker ⊔ j.ker = ⊤
  first : Loop f π root i (ends 0) (ends 1)
  last : Loop f π root j (ends 2) (ends 3)

namespace Paired
variable {ρ : R ⟶ S} (d : Paired f π ρ)

abbrev ν := d.root ≫ f

theorem dominant [IsContraction f] : IsSchemeTheoreticallyDominant d.ν := by
  have hf : f.ker = ⊥ := (isSchemeTheoreticallyDominant_iff f).mp inferInstance
  rw [isSchemeTheoreticallyDominant_iff,← hf,le_antisymm_iff]
  constructor
  · rw [le_ker_iff_comap_eq_bot]
    refine bot_unique (le_trans ?_ d.cover.le)
    refine le_inf ?_ (le_inf d.first.le d.last.le)
    rw [le_ker_iff_comap_eq_bot,← comap_comp]
    exact (d.ν.ker.le_ker_iff_comap_eq_bot _).mp le_rfl
  rw [hf]
  exact bot_le

end Paired
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
