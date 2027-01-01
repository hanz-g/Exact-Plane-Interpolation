import EPI.SeamGlobalBridgeCoordinate

/-! The polynomial coordinate agrees on all sections and hence on the entire equation chart. -/
namespace EPI.Incidence.Coble.GlobalBridge
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.SplitSections EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.LocalDisk
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPI.Incidence.Coble.ParameterOpen
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {i k : Fin 2}
variable {U W : ParameterOpen.Window e F} {Q Q' : NormalBase.Quartics (point e)}
open EPI.Incidence.Coble.ProjectiveRows
open EPI.Incidence.Coble.Normal
variable {v₀ : Ten → Geometric K × Geometric K} {q f : Bridge.Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y f}
variable (r : Resolution V) (Q : NormalBase.Quartics (point e))
variable [CharZero K] [IsAlgClosed K] (s : Side)
omit [CharZero K] [IsAlgClosed K] in
theorem value_over (a : K) :
    structureMap K A ≫ Copies.value a =
      Spec.map (CommRingCat.ofHom ((algebraMap K A).comp (Polynomial.aeval a).toRingHom)) := by
  rw [structureMap,Copies.value,LineScheme.pull,← Spec.map_comp,← CommRingCat.ofHom_comp]

theorem readout_evaluation (j : Index V) (l : Fin (number s)) :
    Spec.map (CommRingCat.ofHom (valueAt Q s j l)) ≫ piece r Q s j ≫ readout r Q s =
      Spec.map (CommRingCat.ofHom (valueAt Q s j l)) ≫ Spec.map (CommRingCat.ofHom (mapVariable Q s j)) := by
  rw [← Category.assoc,on_locus,Category.assoc,branch_readout,← Category.assoc,ground_lower,
    ← Spec.map_comp,← CommRingCat.ofHom_comp,substitution]
  exact value_over (A:=GroundRing Q j) (parameter e s l)

theorem readout_restrict (j : Index V) :
    piece r Q s j ≫ readout r Q s = Spec.map (CommRingCat.ofHom (mapVariable Q s j)) :=
  Copies.ext_evaluations (solution j.1.2.val Q j.1.1 j.2 s) (readout_evaluation r Q s j)

end
end EPI.Incidence.Coble.GlobalBridge
