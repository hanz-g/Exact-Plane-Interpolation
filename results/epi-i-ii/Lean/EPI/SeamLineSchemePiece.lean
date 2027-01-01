import EPI.SeamLineSchemeOpen

/-! The selected affine pieces immerse into the line, hitting the entire specified principal open. -/
namespace EPI.Incidence.Coble.LineScheme
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPI.Incidence.Coble.ParameterOpen
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {i k : Fin 2}
variable {U W : ParameterOpen.Window e F} {Q Q' : NormalBase.Quartics (point e)}
def invCoord (U : ParameterOpen.Window e F) (Q : NormalBase.Quartics (point e)) (i : Fin 2) :=
  fromSurface (U.piece Q i) (Classical.choice (U.iso Q i))

theorem invCoord_X : invCoord U Q i X = coordinate (U.piece Q i) := reads _ _

def pieceMap (U : ParameterOpen.Window e F) (Q : NormalBase.Quartics (point e)) (i : Fin 2) :
    affine (Surface (U.piece Q i)) ⟶ LineScheme.line K :=
  pull (invCoord U Q i) ≫ chart K i

instance open_piece : IsOpenImmersion (pieceMap U Q i) := by
  unfold pieceMap invCoord
  infer_instance

theorem piece_range (x : PrimeSpectrum (Polynomial K))
    (h : principal (U.piece Q i) ∉ x.asIdeal) :
    ∃ y, pieceMap U Q i y = chart K i x := by
  let d := Classical.choice (U.iso Q i)
  obtain ⟨z,b⟩ := reaches_prime (U.piece Q i) x h
  refine ⟨pull d.iso.toAlgHom z,?_⟩
  change (pull (fromSurface _ d) ≫ chart K i) _ = _
  have m : pull d.iso.toAlgHom ≫ pull d.iso.symm.toAlgHom = 𝟙 _ := by
    rw [← pull_comp,show d.iso.toAlgHom.comp d.iso.symm.toAlgHom = AlgHom.id K _ from
      AlgHom.ext (fun x => d.iso.apply_symm_apply x),pull_id]
  rw [fromSurface,pull_comp,← Scheme.Hom.comp_apply,← Category.assoc,← Category.assoc,m,
    Category.id_comp,Scheme.Hom.comp_apply,b]

end
end EPI.Incidence.Coble.LineScheme
