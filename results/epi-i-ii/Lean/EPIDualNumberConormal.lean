import EPILiftingWithoutH2
import EPIDualNumberFibre

/-! Apply the embedded criterion to the actual fibre of a flat scheme
over k[ε]. One parameter row works simultaneously for all marked
Cartier divisors and all extensions of their line bundles. -/
namespace EPI.ActualNormalConnecting.Realized
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ExtRow.Thickening LineExtension
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  [Y.Over (Spec (CommRingCat.of k))] (i : Y ⟶ X) {ε : Γ(X, ⊤)}
  (T : Thickening ε (central i)) (M : InvertibleSheaf X)
  (C : Realized k ((pullback i).obj M.obj))

/-- A row with the actual ambient conormal as middle term. -/
def EmbeddedRow : Prop :=
  ∃ (a : unitLine C.ideal.subscheme ⟶ actualConormal i M C)
    (b : actualConormal i M C ⟶ conormal C.ideal)
    (z : a ≫ b = 0) (s : (ShortComplex.mk a b z).ShortExact),
    restrictedObstruction i T M C = C.cls ⟨_,a,b,z,s⟩ ∧
    (∀ R : C.rows, (∃! e, (show C.rows from ⟨_,a,b,z,s⟩).Fixed R e) ↔
      restrictedObstruction i T M C = C.cls R) ∧
    ((∃! r : conormal C.ideal ⟶ actualConormal i M C, r ≫ b = 𝟙 _) ↔ Lifts i M C)

theorem embedded_of_h1 [IsClosedImmersion i] [IsIntegral Y] (hp : T.p = quotient i)
    (h1 : Subsingleton (Cohomology (line Y) 1)) : EmbeddedRow i T M C := by
  obtain ⟨_,a,b,z,s,_,_,e⟩ := embedded i T M C hp
  let S : C.rows := ⟨_,a,b,z,s⟩
  refine ⟨a,b,z,s,e,fun R => ?_,?_⟩
  · exact (classify_rigid C.cartier C.rigid S R).trans (congrArg (· = C.cls R) e.symm).to_iff
  · exact (unique_lift C.cartier C.rigid S).trans
      ((congrArg (· = 0) e.symm).to_iff.trans (obstruction_zero_of_h1 i T M C hp h1))

abbrev fibre (k : Type u) [Field k] (f : X ⟶ Spec (CommRingCat.of (DualNumber k))) :=
  Limits.pullback f (Spec.map (reduction k))

theorem first_order (k : Type u) [Field k] (f : X ⟶ Spec (CommRingCat.of (DualNumber k)))
    [Flat f] [(fibre k f).Over (Spec (CommRingCat.of k))] [IsIntegral (fibre k f)]
    (h1 : Subsingleton (Cohomology (line (fibre k f)) 1)) :
    ∃ T : Thickening (parameterOn k f) (central (special k f)),
      T.p = quotient (special k f) ∧
      ∀ (M : InvertibleSheaf X) (C : Realized k ((pullback (special k f)).obj M.obj)),
        EmbeddedRow (special k f) T M C := by
  obtain ⟨T,hp⟩ := dual_fibre k f
  exact ⟨T,hp,fun M C => embedded_of_h1 (special k f) T M C hp h1⟩

end
end EPI.ActualNormalConnecting.Realized
