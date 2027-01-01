import EPIPaperIActualOriginalFirstFrontOverlapConductor
import EPIPaperIActualOriginalFirstConductorSquareLine
import EPI.SeamExceptionalWeightResult

/-! Actual original strict old exceptional weight of class J is the
square of the center ideal pulled to the old blowup. On the true common
normalization chart D(V₀) ∩ D(Xᵢ), the pullback of this same center
square along the actual original sextic map equals the literal binary
conductor-square ideal. The global cover is a subsequent step. -/
namespace EPI.Incidence.Coble.FirstNormalNativeConductor
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.FirstNormalNativeLine
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

/-- Actual original marked exceptional J weight, not the ideal of an
auxiliary plane or a divisor-class equality. -/
theorem actual_original_first_J_weight_is_center_comap_square
    (W : Ten → Fin 2 → K) (d : Separated W) :
    ExceptionalWeight.weight W (ordersOf EPI.Incidence.Coble.J) =
      ((centre W).comap (down W))^2 := by
  change ExceptionalWeight.weight W (fun _ => 2) = (BlowCenter.exceptional W)^2
  apply ExceptionalWeight.compare d
  · have hOff : (centre W).comap (outside W).ι = 1 := by
      rw [one_eq_top,comap_eq_top_iff]
      exact top_unique fun y _ => y.2
    rw [ExceptionalWeight.away d,comap_pow]
    change 1 = (((centre W).comap (down W)).comap (plain W))^2
    rw [← comap_comp,plain_down,hOff,one_pow]
  · intro j L i
    rw [ExceptionalWeight.radial_weight d,comap_pow]

private theorem native_affine_ideal_sheaf_pow {R : Type u} [CommRing R]
    (I : Ideal R) (n : ℕ) :
    BlowCenter.sheaf (I^n) = (BlowCenter.sheaf I)^n := by
  simp only [BlowCenter.sheaf,Ideal.map_pow,ofIdealTop_pow]

variable (e : FieldOfDefinition →+* K) [CharZero K]
theorem actual_original_first_front_overlap_conductor_square_scheme
    (d : Separated (specialList e)) (Q : NormalBase.Quartics (point e)) (i : Fin 2) :
    let f := Spec.map (CommRingCat.ofHom (originalFrontConductorOverlapFromForm K e i).toRingHom) ≫
      markedSexticSourceChart K e 0
    (((centre (specialList e)).comap (actualOriginalMarkedSexticToPlane K e))^2).comap f =
      (originalFirstConductorSquareIdeal K e).comap f := by
  let S := OriginalFrontConductorOverlap K e i
  let f := Spec.map (CommRingCat.ofHom (originalFrontConductorOverlapFromForm K e i).toRingHom) ≫
    markedSexticSourceChart K e 0
  let φ := originalFrontConductorOverlapPlaneMap K e i
  let R := originalFrontConductorOverlapFromBinary K e i
  let ψ := R.comp (ProjCoordinates.normalized K i)
  let D := originalFrontConductorOverlapDehom K e i
  let I := RingHom.ker (ProjectiveMarks.readings (specialList e))
  let ν := actualOriginalMarkedSexticToPlane K e
  let H := originalFirstConductorSquareIdeal K e
  let C := centre (specialList e)
  obtain ⟨hSource,hPlane⟩ := actual_original_first_front_overlap_scheme_arrows K e i
  have hν : f ≫ ν = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ProjectiveMarks.front K := hPlane
  have hL : (C.comap ν).comap f = BlowCenter.sheaf (Ideal.map φ.toRingHom I) := by
    rw [← comap_comp,hν,comap_comp,BlowCenter.front_formula d,BlowCenter.pull_spec]
  have hL' : ((C.comap ν)^2).comap f =
      BlowCenter.sheaf (Ideal.span (Set.singleton
        (D (EPI.Incidence.Image.conductor (point e)^2)))) := by
    rw [comap_pow,hL,← native_affine_ideal_sheaf_pow,← Ideal.map_pow]
    exact congrArg BlowCenter.sheaf
      (actual_original_first_front_overlap_conductor_square_ideal K e Q i)
  have hRead : ψ.toRingHom.comp (ProjCoordinates.affineRead K i) = R.toRingHom := by
    apply RingHom.ext
    intro z
    change R (ProjCoordinates.normalized K i (ProjCoordinates.affineRead K i z)) = R z
    exact congrArg R (DFunLike.congr_fun (ProjCoordinates.normalized_read K i) z)
  have hBinary : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ ProjCoordinates.inclusion K i = f := by
    change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (ProjCoordinates.affineRead K i)) ≫
        Proj.awayι (markedBinaryGrade K) (X i) (ProjCoordinates.lin K i) Nat.one_pos) = f
    rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hRead]
    exact hSource.symm
  have hR : H.comap f =
      BlowCenter.sheaf (Ideal.span (Set.singleton
        (D (EPI.Incidence.Image.conductor (point e)^2)))) := by
    rw [← hBinary,comap_comp,
      show H.comap (ProjCoordinates.inclusion K i) =
        Hypersurface.localIdeal (EPI.Incidence.Image.conductor (point e)^2) i from
          Hypersurface.restrict (actual_original_first_conductor_square_hom K e) i]
    change (Hypersurface.principal
      (ProjCoordinates.dehom K i (EPI.Incidence.Image.conductor (point e)^2))).comap
        (Spec.map (CommRingCat.ofHom ψ.toRingHom)) = _
    rw [Hypersurface.pull]
    rfl
  exact hL'.trans hR.symm

end
end EPI.Incidence.Coble.FirstNormalNativeConductor
