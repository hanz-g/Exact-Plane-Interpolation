import EPIPaperICommonLiftSigns
import EPIMotionLiftedLine

/-! Lift the single nonzero normalization constant by a unit on the moving blowup. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ProjectiveMarks BlowCenter BlowBase AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open Hartogs
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {v : Ten → K × K} (w : Motion K)
variable (j : Surface (coordinates v) ⟶ Surface (coordinates (movingSites v w)))
  (p : down (coordinates v) ≫ planeMap (residue K) =
    j ≫ down (coordinates (movingSites v w)))


theorem scalar_unit {A : Type u} [CommRing A] {Y : Scheme.{u}} (f : Y ⟶ Copies.SpecOf A)
    {x : A} (hx : IsUnit x) : IsUnit (Hartogs.scalar Y f x) :=
  (hx.map (show A →+* Γ(Spec (CommRingCat.of A),⊤) from
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)).map f.appTop.hom

include p in
theorem lift_units (x : K) (hx : x ≠ 0) :
    ∃ a : Γ(Surface (coordinates (movingSites v w)),⊤)ˣ,
      j.appTop a.val = baseRingToGlobalSections K (Surface (coordinates v)) x := by
  have q : j ≫ BlowCenter.family (coordinates (movingSites v w)) =
      BlowCenter.family (coordinates v) ≫ PlaneBase.ofRing (residue K) := by
    unfold BlowCenter.family
    rw [← Category.assoc,← p,Category.assoc,(plane_square (residue K)).w,Category.assoc]
  have t : IsUnit (Hartogs.scalar _ (BlowCenter.family (coordinates (movingSites v w)))
      (liftK K x)) :=
    scalar_unit _ ((isUnit_iff_ne_zero.mpr hx).map (liftK K))
  exact ⟨t.unit,scalar_res (residue K) j _ _ q (liftK K x)⟩

include p in
theorem common_unit {M : (Surface (coordinates v)).Modules} (C : Realized K M)
    (N : InvertibleSheaf (Surface (coordinates (movingSites v w))))
    (d e : M ≅ (pullback j).obj N.obj) :
    ∃ a : Γ(Surface (coordinates (movingSites v w)),⊤)ˣ,
      e.hom.app ⊤ C.section₀ = j.appTop a.val • d.hom.app ⊤ C.section₀ := by
  obtain ⟨x,h,r⟩ := equation_unit C j N e d
  obtain ⟨a,t⟩ := lift_units w j p x h
  exact ⟨a,by rw [t]; exact r⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
