import EPI.SeamLineSchemeGround

/-! Identification over the field with the unique morphism restricting to the affine structure maps. -/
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
open EPI.Incidence.Coble.Normal
variable {v₀ : Ten → Geometric K × Geometric K} {q f : Bridge.Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y f}
variable (b : Resolution V) (Q : NormalBase.Quartics (point e))

def ground : center b Q ⟶ affine K := (normalization b Q).hom ≫ base K

theorem ground_restrict (j : Label V) :
    includePiece b Q j ≫ ground b Q = structureMap K (Surface (algebra Q j)) := by
  rw [ground,← Category.assoc,on_piece]
  exact piece_structure j.2.val Q j.1

theorem ground_unique (d : center b Q ⟶ affine K)
    (h : ∀ j : Label V, includePiece b Q j ≫ d = structureMap K (Surface (algebra Q j))) :
    d = ground b Q := by
  apply (whole b Q).gluedCover.openCover.hom_ext
  intro j
  exact (h j).trans (ground_restrict b Q j).symm

def overIso : Over.mk (ground b Q) ≅ Over.mk (base K) :=
  Over.isoMk (normalization b Q) rfl

theorem compare_ground (Q' : NormalBase.Quartics (point e)) :
    (comparison b Q Q').hom ≫ ground b Q' = ground b Q := by
  simp [ground,comparison]

end
end EPI.Incidence.Coble.LineScheme
