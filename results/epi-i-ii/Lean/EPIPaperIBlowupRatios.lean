import EPIPaperIBlowupSaturation

/-! Read the normalized ratio as the actual Rees coordinate, both in the surface and after restriction. -/
namespace EPI.Incidence.Coble.ModifiedChart
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open Polynomial
variable {K : Type*} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A B : Type*} [CommRing A] [CommRing B] {x y : A}

open TauCeti.Localization

def rawRatio (I : Ideal A) (x : A) {y : A} (b : y ∈ I) : Native I x :=
  ⟨divBy y x,Ideal.divBy_mem_affineBlowup b⟩

theorem native_coord (I : Ideal A) (x : A) (b : y ∈ I) :
    coeff I x x * rawRatio I x b = coeff I x y :=
  Ideal.algebraMap_mul_algHom_divBy (AlgHom.id A (Native I x)) b

theorem second_mem {I : Ideal A} (l : pairIdeal x y = I) : y ∈ I := by
  rw [← l,pairIdeal]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

def ambientRatio (S : Expansion K m) (i : Face) : SurfaceChart S i :=
  rawRatio _ _ (second_mem (turn S i))

def curveRatio (S : Expansion K m) (i : Face) : CurveChart S i :=
  rawRatio _ _ (second_mem (on_curve_centre S i))

theorem Square.ambient_X (q : Square S i) :
    q.ambient (onFace i S X) = ambientRatio S i := by
  apply native_reg
  dsimp only
  rw [ambientRatio,native_coord]
  change surfacePull S i (scale i S) * _ = surfacePull S i (other i S)
  rw [← q.ambient_map,← q.ambient_map,← map_mul]
  exact congrArg q.ambient ((Reconstruct.equation _ _ _).mp (onFace_zero i S))

theorem Square.curve_X (q : Square S i) :
    q.strict (sectionMap S i X) = curveRatio S i := by
  apply native_reg
  dsimp only
  rw [curveRatio,native_coord]
  change curvePull S i (scale i S) * _ = curvePull S i (other i S)
  rw [← q.strict_map,← q.strict_map,← map_mul]
  exact congrArg q.strict ((Reconstruct.equation _ _ _).mp (kills S i).1)

theorem restrict_ratio (a : Entire S) (i : Face) :
    restrictCurve S i (ambientRatio S i) = curveRatio S i := by
  obtain ⟨q⟩ := square a i
  rw [← q.ambient_X,q.compatible]
  exact q.curve_X

end
end EPI.Incidence.Coble.ModifiedChart
