import EPIDirectionZero

/-! Identify a fixed central bundle with the restriction of a
relative line bundle. No replacement of the central divisor is made. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting Thickening
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
variable {X Z : Scheme.{u}} {i : Z ⟶ X}


variable {V : Type v} {L : Z.Modules}

structure LiftedLine (d : V → Direction i) (L : Z.Modules) where
  M : InvertibleSheaf X
  u : L ≅ (pullback i).obj M.obj
  N : ∀ v, InvertibleSheaf (d v).Y
  e : ∀ v, (pullback (d v).f).obj M.obj ≅ (N v).obj

namespace LiftedLine
variable {d : V → Direction i} (P : LiftedLine d L)

abbrev onSlice (v : V) : L ≅ (pullback (d v).j).obj (P.N v).obj :=
  P.u ≪≫ (d v).induced P.M (P.N v) (P.e v)

abbrev value (a : unitLine Z ⟶ L) (v : V) :=
  directionClass (d v).j (d v).T (P.N v) (P.onSlice v) a

theorem transport (a : unitLine Z ⟶ L) (v : V) :
    P.value a v =
      cohomologyMap P.u.inv 1 ((d v).obstruction P.M (P.N v) (P.e v) (a ≫ P.u.hom)) := by
  unfold value Direction.obstruction directionClass onSlice onCentre
  simp only [Iso.trans_hom,Iso.trans_inv,Category.assoc]
  rw [← Hmap_comp]
  simp only [Category.assoc]

variable {k : Type u} [Field k] [Z.Over (Spec (CommRingCat.of k))]
  [AddCommGroup V] [Module k V] {ι : Type w}

theorem linear [IsClosedImmersion i] {s : ι → Γ(X,⊤)} (t : ι → V →ₗ[k] k)
    (gen : i.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range s)))
    (eval : ∀ v, (d v).Evaluates s t v) (a : unitLine Z ⟶ L) :
    ∃ l : V →ₗ[k] Cohomology L 1, ∀ v, l v = P.value a v := by
  obtain ⟨l,hl⟩ := Direction.linear t gen d eval P.M P.N P.e (a ≫ P.u.hom)
  refine ⟨(cohomologyMapBaseLinear k Z P.u.inv 1).comp l,fun v => ?_⟩
  exact (congrArg (cohomologyMap P.u.inv 1) (hl v)).trans (P.transport a v).symm

end LiftedLine
end
end EPI.ExtRow
