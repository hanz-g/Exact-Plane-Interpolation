import EPIPaperICommonLineCoverAffineSections

/-! I, §§7–8. On two affine lines with reciprocal parameter, the transition of each basis vector determines the full linear space of global sections, including negative degrees. -/

namespace EPI.FastChain.LineCover
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {U O : X.Opens} {M : X.Modules} {ι : Type} {K : Type u} [Field K]

section
/-! A transition on the basis vectors controls the matching of all section coefficients. -/
variable [X.Over (Spec (.of K))] [Fintype ι]
attribute [local instance] openAlgebra
variable {a : AffineFrame K ι M U} {b : AffineFrame K ι M O} {d : ι → ℤ}

structure Diagonal (a : AffineFrame K ι M U) (b : AffineFrame K ι M O) (d : ι → ℤ) : Prop where
  cover : U ⊔ O = ⊤
  chart : Reciprocal (a.onOverlap (SplitChart.left U O)) (b.onOverlap (SplitChart.right U O))
  frame : ∃ c : Module.Basis ι Γ(X,U ⊓ O) ((sectionsFunctor (U ⊓ O)).obj M),
    (∀ i, shrink M (SplitChart.left U O) (a.basis i) = c i) ∧
    (∀ i, shrink M (SplitChart.right U O) (b.basis i) =
      power (a.onOverlap (SplitChart.left U O) Polynomial.X)
        (b.onOverlap (SplitChart.right U O) Polynomial.X) (d i) • c i)

theorem Diagonal.joint_iff (h : Diagonal a b d) (p q : ι → Polynomial K) :
    Joint (a.pack p) (b.pack q) ↔
    (∀ i, p i ∈ Polynomial.degreeLT K (d i+1).toNat) ∧ q = fun i => Polynomial.reflect (d i).toNat (p i) := by
  obtain ⟨c,e,g⟩ := h.frame
  change shrink M (SplitChart.left U O) (a.pack p) = shrink M (SplitChart.right U O) (b.pack q) ↔ _
  rw [← c.equivFun.injective.eq_iff,
    a.restrict_pack _ c (fun _ => 1) (fun i => by rw [e,one_smul]),
    b.restrict_pack _ c _ g,funext_iff,funext_iff (f:=q),← forall_and]
  apply forall_congr'
  intro i
  rw [mul_one,power_match h.chart,match_iff h.chart]
end

section
/-! Restriction to one of the two charts detects a global section. This does not require the scheme to be integral. -/
variable [X.Over (Spec (.of K))] [Fintype ι]
attribute [local instance] openAlgebra
variable {a : AffineFrame K ι M U} {b : AffineFrame K ι M O} {d : ι → ℤ}

theorem AffineFrame.on_global (a : AffineFrame K ι M U) (s : Γ(M,⊤)) :
    a.pack (a.read s) = M.presheaf.map U.leTop.op s :=
  a.pack_coord _

theorem Diagonal.read_pair (h : Diagonal a b d) (s : Γ(M,⊤)) :
    (∀ i, a.read s i ∈ Polynomial.degreeLT K (d i+1).toNat) ∧
    b.read s = fun i => Polynomial.reflect (d i).toNat (a.read s i) := by
  apply (h.joint_iff (a.read s) (b.read s)).mp
  rw [a.on_global,b.on_global]
  exact joint_global s

theorem Diagonal.detects (h : Diagonal a b d) : Function.Injective a.read := by
  intro s t e
  have z : b.read s = b.read t := by rw [(h.read_pair s).2,(h.read_pair t).2,e]
  apply ((joint_global (U:=U) (O:=O) t).glue h.cover).unique _ ⟨rfl,rfl⟩
  constructor
  · rw [← a.on_global,← a.on_global,e]
  · rw [← b.on_global,← b.on_global,z]
end

section
/-! Construct the unique global section for every tuple of polynomials in the exact degree interval. -/
variable [X.Over (Spec (.of K))] [Fintype ι]
attribute [local instance] openAlgebra
variable {a : AffineFrame K ι M U} {b : AffineFrame K ι M O} {d : ι → ℤ}

theorem Diagonal.realize (h : Diagonal a b d) (p : ι → Polynomial K)
    (hp : ∀ i, p i ∈ Polynomial.degreeLT K (d i+1).toNat) : ∃! s : Γ(M,⊤), a.read s = p := by
  let q (i : ι) := Polynomial.reflect (d i).toNat (p i)
  obtain ⟨s,⟨z,_⟩,_⟩ := ((h.joint_iff p q).mpr ⟨hp,rfl⟩).glue h.cover
  have e : a.read s = p := by
    change a.coord (M.presheaf.map U.leTop.op s) = p
    rw [z,a.coord_pack]
  exact ⟨s,e,fun _ w => h.detects (w.trans e.symm)⟩

theorem Diagonal.range (h : Diagonal a b d) (p : ι → Polynomial K) :
    p ∈ LinearMap.range a.read ↔ ∀ i, p i ∈ Polynomial.degreeLT K (d i+1).toNat := by
  constructor
  · rintro ⟨s,rfl⟩
    exact (h.read_pair s).1
  · exact fun hp => (h.realize p hp).exists
end

section
/-! A linear equivalence with the untruncated global sections of the sheaf itself. No positivity or common degree assumption. -/
variable [X.Over (Spec (.of K))] [Fintype ι]
attribute [local instance] openAlgebra
variable {a : AffineFrame K ι M U} {b : AffineFrame K ι M O} {d : ι → ℤ}
namespace Diagonal
variable (h : Diagonal a b d) (k : ι → ℕ) (e : ∀ i, (d i+1).toNat = k i)

def sectionMap : Γ(M,⊤) →ₗ[K] (∀ i, Polynomial.degreeLT K (k i)) where
  toFun s i := ⟨a.read s i,by rw [← e i];exact (h.read_pair s).1 i⟩
  map_add' s t := by
    funext i
    apply Subtype.ext
    exact congrFun (a.read.map_add s t) i
  map_smul' r s := by
    funext i
    apply Subtype.ext
    exact congrFun (a.read.map_smul r s) i

def sections : Γ(M,⊤) ≃ₗ[K] (∀ i, Polynomial.degreeLT K (k i)) :=
  LinearEquiv.ofBijective (h.sectionMap k e) (by
    constructor
    · intro s t w
      apply h.detects
      exact funext fun i => congrArg Subtype.val (congrFun w i)
    · intro p
      obtain ⟨s,hs,_⟩ := h.realize (fun i => (p i).val)
        (fun i => by rw [e i];exact (p i).property)
      exact ⟨s,funext fun i => Subtype.ext (congrFun hs i)⟩)

theorem sections_apply (s : Γ(M,⊤)) (i : ι) :
    (h.sections k e s i).val = a.read s i := rfl

end Diagonal
end

end
end EPI.FastChain.LineCover
