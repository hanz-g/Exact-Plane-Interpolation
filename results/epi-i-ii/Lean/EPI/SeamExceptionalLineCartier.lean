import EPI.SeamExceptionalLineDirections

/-! The exceptionals form a smooth relative curve and a relative effective Cartier divisor, stable under every change of the base ring. -/
namespace EPI.Incidence.Coble.ExceptionalLine
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.RadialChart
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
theorem in_support (x : Divisor W) :
    down W (inc W x) ∈ (centre W).support := by
  have h : inc W x ∈ ((centre W).comap (down W)).support :=
    (BlowCenter.exceptional W).range_subschemeι.le (Set.mem_range_self _)
  rw [support_comap] at h
  exact h

theorem avoid_plain (x : Divisor W) : inc W x ∉ Set.range (plain W) := by
  change inc W x ∉ (plain W).opensRange
  rw [plain_range]
  exact fun h => h (in_support x)

theorem cover_lines (d : Separated W) (U : Neighborhoods W) (x : Divisor W) :
    ∃ j i, x ∈ Set.range (direction d (U j) i) := by
  obtain ⟨j,i,h⟩ := (covering d U (inc W x)).resolve_left (avoid_plain x)
  exact ⟨j,i,by rw [direction_range];exact h⟩

set_option backward.isDefEq.respectTransparency false in
theorem smooth (d : Separated W) : SmoothOfRelativeDimension 1 (toGround W) := by
  apply by_points (p:=@SmoothOfRelativeDimension 1)
  intro x
  obtain ⟨j,i,h⟩ := cover_lines d (chooseAll d) x
  refine ⟨_,direction d (chooseAll d j) i,direction_open _ _ _,h,?_⟩
  rw [direction_base]
  exact ProperBridge.smooth_chart R 1

theorem proper [IsNoetherianRing R] (W : Ten → Fin 2 → R) : IsProper (toGround W) := by
  have := proper_surface W
  unfold toGround
  infer_instance

theorem relative (d : Separated W) :
    (BlowCenter.exceptional W).IsRelativeEffectiveCartier (BlowCenter.family W) := by
  have := smooth d
  have := SmoothOfRelativeDimension.smooth 1 (toGround W)
  exact ⟨exceptional_cartier W,inferInstanceAs (Flat (toGround W))⟩

end
end EPI.Incidence.Coble.ExceptionalLine
