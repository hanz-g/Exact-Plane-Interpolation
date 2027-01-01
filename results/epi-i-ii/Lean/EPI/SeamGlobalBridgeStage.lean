import EPI.SeamGlobalBridgeDeterminant

/-! Simultaneous determinant and parameter localization retains the actual two row tests. -/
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
variable (U : ParameterOpen.Window e F) (Q : NormalBase.Quartics (point e)) (i : Fin 2)
variable (b : Bool)

abbrev Stage := Localization.Away (factor U Q i b)

def localize : Surface (U.piece Q i) →ₐ[K] Stage U Q i b :=
  IsScalarTower.toAlgHom K _ _

def pointMap : H 2 K →ₐ[K] Stage U Q i b :=
  (localize U Q i b).comp (ParameterOpen.project _)

instance toSurface : IsOpenImmersion (pull (localize U Q i b)) :=
  IsOpenImmersion.of_isLocalization (S:=Stage U Q i b) (factor U Q i b)

theorem through [CharZero K] [IsAlgClosed K] (x : SpecOf (Surface (U.piece Q i))) :
    ∃ c : Bool, ∃ y, pull (localize U Q i c) y = x := by
  obtain ⟨c,h⟩ := has_factor U Q i x
  exact ⟨c,(Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range (Stage U Q i c)
    (factor U Q i c)) x).mpr h⟩

theorem rows [CharZero K] [IsAlgClosed K] :
    Active e U.fast U.slow (first K b) (second K b) (pointMap U Q i b).toRingHom := by
  apply ProjectiveRows.active U.chart.bridges.regular U.chart.bridges.splice.same _ U.admissible
  · exact (mask_inv U Q i).map (localize U Q i b)
  · exact IsLocalization.Away.algebraMap_isUnit (factor U Q i b)
  · change localize U Q i b (ParameterOpen.project _ (residualBase U.fast)) = 0
    rw [center_eq,map_zero]

end
end EPI.Incidence.Coble.GlobalBridge
