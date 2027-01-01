import EPIPaperICommonFastModelFourBranches

/-! I, §7.1. The marked special fibre with its four-point presentation. -/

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
/-! I, §7.1. A marked special curve presented as a line with four paired points. -/
variable {R : Scheme.{u}} {ρ : R ⟶ Spec (.of K)} {m : Spec (.of K) ⟶ R}
    {b : Z ⟶ Spec (.of K)}
open IsLocalRing

/-- A finite presentation of the special fibre by a smooth line with two
pairs identified. The equalizer is on every open, not just at closed points. -/
structure FourPoint (ρ : R ⟶ Spec (.of K)) (m : Spec (.of K) ⟶ R)
    (b : Z ⟶ Spec (.of K)) where
  ν : R ⟶ Z
  finite : IsFinite ν
  surj : Function.Surjective ν
  integral : IsIntegral Z
  base : ν ≫ b = ρ
  mark : m ≫ ρ = 𝟙 _
  q : Fin 4 → (Spec (.of K) ⟶ R)
  rational : ∀ i, q i ≫ ρ = 𝟙 _
  separate : ∀ i j, i ≠ j → q i (closedPoint K) ≠ q j (closedPoint K)
  first : q 0 ≫ ν = q 1 ≫ ν
  second : q 2 ≫ ν = q 3 ≫ ν
  distinct : ν (q 0 (closedPoint K)) ≠ ν (q 2 (closedPoint K))
  equalizer : ∀ {V : Z.Opens} (s : Γ(R,ν ⁻¹ᵁ V)), (∃! t : Γ(Z,V), ν.app V t = s) ↔
    SameValue (q 0) (q 1) s ∧ SameValue (q 2) (q 3) s
  O : Z.Opens
  mem : ∀ z, z ∈ O ↔ z ≠ ν (q 0 (closedPoint K)) ∧ z ≠ ν (q 2 (closedPoint K))
  ends : ∀ y, y ∈ ν ⁻¹ᵁ O ↔ ∀ i, y ≠ q i (closedPoint K)
  iso : IsIso (ν ∣_ O)
  inside : ν (m (closedPoint K)) ∈ O

theorem point_closed {p : Spec (.of K) ⟶ Z} [IsSeparated b] (h : p ≫ b = 𝟙 _) :
    IsClosed ({p (closedPoint K)} : Set Z) := by
  have := p.isClosedImmersion_of_comp_eq_id h
  have e : Set.range p = {p (closedPoint K)} := by
    ext y
    constructor
    · rintro ⟨t,rfl⟩
      rw [Subsingleton.elim t (closedPoint K)]
      rfl
    rintro rfl
    exact ⟨_,rfl⟩
  rw [← e]
  exact p.isClosedEmbedding.isClosed_range
end

section
/-! I, §7.1. Identification of the marked integral special fibre and its open normalization. -/
variable {R : Scheme.{u}} {ρ : R ⟶ Spec (.of K)} {m : Spec (.of K) ⟶ R}
    {b : Z ⟶ Spec (.of K)}
open IsLocalRing

theorem Paired.presentation {f : X ⟶ Z} [IsContraction f] {π : X ⟶ Spec (.of K)}
    (d : Paired f π ρ) [IsSeparated b] [IsSeparated ρ] [IsIntegral R]
    [TopologicalSpace.NoetherianSpace R] (dim : topologicalKrullDim R ≤ 1)
    (w : f ≫ b = π) (t : m ≫ ρ = 𝟙 _)
    {V : Z.Opens} (v : IsAffineOpen V) (e : d.ν ⁻¹ᵁ V = m.ker.support.compl) :
    ∃ z : FourPoint ρ m b, z.ν = d.ν ∧ z.q = d.ends := by
  have := m.isClosedImmersion_of_comp_eq_id t
  let x := closedPoint K
  have := d.two_points e x
  obtain ⟨fin,I,s⟩ := d.finite dim
  have p : d.ν ≫ b = ρ := by rw [ν,Category.assoc,w,d.base]
  have h (i) : IsClosed ({d.ν (d.ends i x)} : Set Z) :=
    point_closed (p:=d.ends i ≫ d.ν) (b:=b) (by rw [Category.assoc,p,d.rational])
  let O : Z.Opens := ⟨_,((h 0).union (h 2)).isOpen_compl⟩
  have ho (z : Z) : z ∈ O ↔ z ≠ d.ν (d.ends 0 x) ∧ z ≠ d.ν (d.ends 2 x) :=
    not_or
  have a : d.ν (m x) ∉ V := fun u => e.le u (m.range_subset_ker_support ⟨_,rfl⟩)
  have b₀ (i) : d.ν (m x) ≠ d.ν (d.ends i x) := fun r =>
    a (r.symm ▸ d.ends_in e i x)
  exact ⟨⟨d.ν,fin,s,I,p,t,d.ends,d.rational,fun _ _ w => d.different w x x,
    d.first.pair,d.last.pair,d.distinct_nodes v (d.ends_in e 2 x),fun _ => d.equalizer _,
    O,ho,d.complement x ho,d.off_iso x (fun l => ((ho _).mp l).1 rfl)
      (fun l => ((ho _).mp l).2 rfl),(ho _).mpr ⟨b₀ 0,b₀ 2⟩⟩,rfl,rfl⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
