import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.ResidueField
import BiranIIOriginalSurfaceMarkedCoordinateRoster

/-! A section of a separated scheme over a field is the closed residue point, with its actual kernel. -/
namespace BiranII.JointOrdinary
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable {ι : Type w} [Fintype ι]

theorem rational_point (π : Y ⟶ Spec (.of k)) [IsSeparated π]
    (m : Spec (.of k) ⟶ Y) (a : m ≫ π = 𝟙 _) (x : Spec (.of k)) :
    IsClosed ({m x} : Set Y) ∧ IsIso (Y.fromSpecResidueField (m x) ≫ π) ∧
    m.ker = (Y.fromSpecResidueField (m x)).ker := by
  let _ := m.isClosedImmersion_of_comp_eq_id a
  have c : Set.range m = {m x} := by
    ext z
    rw [Set.mem_singleton_iff]
    exact ⟨fun ⟨y,h⟩ => h.symm.trans (congrArg m (Subsingleton.elim y x)),
      fun h => ⟨x,h.symm⟩⟩
  let b := Spec.map (m.residueFieldMap x)
  let t := (Spec (.of k)).fromSpecResidueField x
  have e : b ≫ Y.fromSpecResidueField (m x) = t ≫ m :=
    m.SpecMap_residueFieldMap_fromSpecResidueField x
  refine ⟨c ▸ m.isClosedEmbedding.isClosed_range,?_,?_⟩
  · have f : b ≫ Y.fromSpecResidueField (m x) ≫ π = t := by
      rw [← Category.assoc,e,Category.assoc,a,Category.comp_id]
    have _ : IsIso (b ≫ Y.fromSpecResidueField (m x) ≫ π) := f.symm ▸ inferInstanceAs (IsIso t)
    exact IsIso.of_isIso_comp_left b _
  rw [← Scheme.Hom.ker_comp_of_isIso t m,← e,Scheme.Hom.ker_comp_of_isIso]

end
end BiranII.JointOrdinary
