import EPIPaperICommonOverlapProductFrames
import EPIPaperICommonLineCoverGlobalEquivalence
import EPIPaperICommonLineCoverDirectImage

/-! I, §7.1. Construct the quasicoherent target on the normalization and glue each coefficient by its transition unit. -/

namespace EPI.FastChain.Overlap
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U O W V : X.Opens} {ι : Type}

section
/-! I, §§7–8. On the normalization, construct the required quasicoherent module and both of its frames from the two affine coordinates and the list of degrees. -/
open CategoryTheory.Limits LineCover
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] [Fintype ι] [DecidableEq ι]
attribute [local instance] openAlgebra

def multiplier (φ : Polynomial K ≃ₐ[K] Γ(X,U)) (ψ : Polynomial K ≃ₐ[K] Γ(X,O))
    (n : ℤ) : Γ(X,U ⊓ O) :=
  power (baseMap (SplitChart.left U O) (φ Polynomial.X))
    (baseMap (SplitChart.right U O) (ψ Polynomial.X)) n

theorem split_bundle (φ : Polynomial K ≃ₐ[K] Γ(X,U)) (ψ : Polynomial K ≃ₐ[K] Γ(X,O))
    (cov : U ⊔ O = ⊤)
    (t : Reciprocal ((baseMap (SplitChart.left U O)).comp φ.toRingEquiv.toRingHom)
      ((baseMap (SplitChart.right U O)).comp ψ.toRingEquiv.toRingHom))
    (d : ι → ℤ) :
    let f := fun k => multiplier φ ψ (d k)
    let G := fun k => line (f k)
    (∀ k, IsUnit (f k)) ∧ (∏ᶜ G).IsQuasicoherent ∧
      ∃ (a : ∀ k, LineFrame (G k) U) (b : ∀ k, LineFrame (G k) O),
        (∀ k, read (left (f k)) U (a k).section₀ = 1) ∧
          Diagonal (M:=∏ᶜ G) ⟨φ,basis a⟩ ⟨ψ,basis b⟩ d := by
  let r := fun k => multiplier φ ψ (d k)
  have units : ∀ i, IsUnit (r i) :=
    fun i => (t.unit.pow (d i).toNat).mul (t.symm.unit.pow (-(d i)).toNat)
  let F := fun i => line (r i)
  have : ∀ i, (F i).IsQuasicoherent := fun i => line_quasi (units i) cov
  choose a l using fun i => read_frame (left (r i)) (fun _ => left_iso (units i))
  choose b v using fun i => read_frame (right (r i)) (fun _ => right_iso (r i))
  let c := fun i => (a i).restrict (SplitChart.left U O)
  refine ⟨units,product_quasi F,a,b,l,cov,t,basis c,restrict_basis a (SplitChart.left U O),?_⟩
  intro i
  have h := fun k => line_transition (units k) (l k) (v k) (SplitChart.left U O) (SplitChart.right U O)
  have e := restrict_transition a b r (SplitChart.left U O) (SplitChart.right U O) h i
  rw [restrict_basis a] at e
  exact e
end

section
/-! I, §7.1. Recover a column of the comparison on the normalization from its two local coefficients. The gluing square is computed after direct image. -/
open CategoryTheory.Limits LineCover
variable {Y : Scheme.{u}} {ν : X ⟶ Y} {F : Y.Modules} {T : Y.Opens}
  {r : Γ(X,U ⊓ O)}

/-- The restrictions of one column to the two polynomial charts, before gluing. -/
structure Column (ν : X ⟶ Y) (F : Y.Modules) (r : Γ(X,U ⊓ O)) where
  lo : F ⟶ (pushforward ν).obj (chart U)
  hi : F ⟶ (pushforward ν).obj (chart O)
  agree : lo ≫ (pushforward ν).map (edge (inf_le_left : U ⊓ O ≤ U) 1) =
    hi ≫ (pushforward ν).map (edge (inf_le_right : U ⊓ O ≤ O) r)

def Column.glue (d : Column ν F r) : F ⟶ (pushforward ν).obj (line r) :=
  ((overlap_square r).map (pushforward ν)).lift d.lo d.hi d.agree

theorem Column.first (d : Column ν F r) :
    d.glue ≫ (pushforward ν).map (left r) = d.lo :=
  ((overlap_square r).map (pushforward ν)).lift_fst _ _ _

theorem Column.second (d : Column ν F r) :
    d.glue ≫ (pushforward ν).map (right r) = d.hi :=
  ((overlap_square r).map (pushforward ν)).lift_snd _ _ _

theorem apply_after {N : X.Modules} (p : F ⟶ (pushforward ν).obj M) (q : M ⟶ N)
    (s : Γ(F,T)) :
    onImage (p ≫ (pushforward ν).map q) T s = q.app (ν ⁻¹ᵁ T) (onImage p T s) := rfl

theorem Column.first_read (d : Column ν F r) (s : Γ(F,T)) :
    read (left r) (ν ⁻¹ᵁ T) (onImage d.glue T s) = onImage d.lo T s := by
  rw [← d.first]
  rfl
end

end
end EPI.FastChain.Overlap
