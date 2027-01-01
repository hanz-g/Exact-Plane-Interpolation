import EPI.SeamCenterProjection

/-! Original marked sextic: exact native front affine-plane arrow on
each actual normalization parameter piece. The degree-six homogeneous
forms are evaluated through the SAME inverse parameter readback.
The denominator is genuinely a unit on that piece. Equality is of
scheme morphisms, using homogeneous unit-rescaling, not points. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble
open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.ParameterOpen
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.ProjCoordinates
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]
variable {e : FieldOfDefinition →+* K} {F : MvPolynomial (Fin 3) K}

abbrev actualOriginalMarkedFrontHomogeneousMap (U : ParameterOpen.Window e F)
    (Q : NormalBase.Quartics (point e)) (i : Fin 2) :
    MvPolynomial (Fin 3) K →+* ParameterOpen.Surface (U.piece Q i) :=
  eval₂Hom (algebraMap K (ParameterOpen.Surface (U.piece Q i)))
    (fun j => LineScheme.invCoord U Q i
      (ParameterOpen.slope K i (EPI.Incidence.Image.V (point e) j)))

/-- The original normalization piece, mapped via genuine degree-six
forms to the old plane, is exactly its old actual front projection. -/
theorem actual_original_marked_front_native_projective_arrow
    (U : ParameterOpen.Window e F) (Q : NormalBase.Quartics (point e)) (i : Fin 2)
    (hFront : U.index = .plain .front) :
    ∃ hu : IsUnit (actualOriginalMarkedFrontHomogeneousMap K U Q i (X 0)),
      Spec.map (CommRingCat.ofHom
        (Away.lift (homogeneousSubmodule (Fin 3) K)
          (actualOriginalMarkedFrontHomogeneousMap K U Q i) hu)) ≫
        Proj.awayι (homogeneousSubmodule (Fin 3) K) (X 0)
          (ProjCoordinates.lin K (0 : Fin 3)) Nat.zero_lt_one =
      LineScheme.pull (ParameterOpen.project (U.piece Q i)) ≫
        ProjectiveMarks.front K := by
  let G := U.piece Q i
  let S := ParameterOpen.Surface G
  let E := Classical.choice (U.iso Q i)
  let a := LineScheme.invCoord U Q i
  let P := ParameterOpen.project G
  let v : Fin 3 → S := fun j => a (ParameterOpen.slope K i (EPI.Incidence.Image.V (point e) j))
  have hDen : G.den = ParameterOpen.slope K i (EPI.Incidence.Image.V (point e) 0) := by
    change ParameterOpen.slope K i (NormalBase.denominator e U.index) = _
    simp only [hFront, NormalBase.denominator, PlaneOverlap.axis]
  have hNum (k : Fin 2) :
      G.num k = ParameterOpen.slope K i (EPI.Incidence.Image.V (point e) (PlaneOverlap.free .front k)) := by
    change ParameterOpen.slope K i (NormalBase.components e U.index k) = _
    simp only [hFront, NormalBase.components]
  have hc : IsUnit (v 0) := by
    change IsUnit (a (ParameterOpen.slope K i (EPI.Incidence.Image.V (point e) 0)))
    rw [← hDen]
    exact (ParameterOpen.den_unit G).map E.iso.symm.toAlgHom
  have hFrac (k : Fin 2) : v 0 * P (X k) = v (PlaneOverlap.free .front k) := by
    change a (ParameterOpen.slope K i (EPI.Incidence.Image.V (point e) 0)) *
      P (X k) = a (ParameterOpen.slope K i (EPI.Incidence.Image.V (point e) (PlaneOverlap.free .front k)))
    rw [← hDen, ← hNum k]
    change E.iso.symm (ParameterOpen.line G G.den) * P (X k) = E.iso.symm (ParameterOpen.line G (G.num k))
    calc
      _ = E.iso.symm (ParameterOpen.line G G.den) * E.iso.symm (ParameterOpen.push G (X k)) :=
        congrArg (E.iso.symm (ParameterOpen.line G G.den) * ·) (E.readback.2 (X k)).symm
      _ = E.iso.symm (ParameterOpen.line G G.den * ParameterOpen.push G (X k)) := (map_mul E.iso.symm _ _).symm
      _ = _ := congrArg E.iso.symm (ParameterOpen.fraction G k)
  have hCoords : v = fun j => v 0 * P (ProjCoordinates.coords K (0 : Fin 3) j) := by
    funext j
    rcases PlaneOverlap.exhaustive .front j with rfl | ⟨k,rfl⟩
    · change v 0 = v 0 * P (ProjCoordinates.coords K (0 : Fin 3) (0 : Fin 3))
      rw [ProjCoordinates.pivot, map_one, mul_one]
    · have hCoord : ProjCoordinates.coords K (0 : Fin 3) (PlaneOverlap.free .front k) = X k :=
        (MovingForm.same_coords (R := K) .front (PlaneOverlap.free .front k)).trans
          (PlaneOverlap.coord_free .front k)
      rw [hCoord]
      exact (hFrac k).symm
  let f := actualOriginalMarkedFrontHomogeneousMap K U Q i
  let g := ProjCoordinates.homogeneousMap (0 : Fin 3) P
  have hf : IsUnit (f (X 0)) := by
    change IsUnit (eval₂Hom (algebraMap K S) v (X 0))
    rw [MvPolynomial.eval₂Hom_X']
    exact hc
  have hg : IsUnit (g (X 0)) := by
    rw [show g (X 0) = 1 from ProjCoordinates.fixed (0 : Fin 3) P]
    exact isUnit_one
  let c := hc.unit
  have hScaleVec : v = fun j => (c : S) * P (ProjCoordinates.coords K (0 : Fin 3) j) :=
    hCoords.trans (congrArg (fun z : S => fun j => z * P (ProjCoordinates.coords K (0 : Fin 3) j))
      hc.unit_spec.symm)
  have hScale (m : ℕ) (T : MvPolynomial (Fin 3) K)
      (hT : T ∈ homogeneousSubmodule (Fin 3) K m) :
      f T = (c : S)^m * g T := by
    have hT' : T.IsHomogeneous m := (mem_homogeneousSubmodule _ _).mp hT
    change eval₂Hom (algebraMap K S) v T = (c : S)^m * g T
    rw [show g = eval₂Hom (algebraMap K S) (fun j => P (ProjCoordinates.coords K (0 : Fin 3) j)) from
      ProjCoordinates.as_eval (0 : Fin 3) P, hScaleVec]
    exact hT'.eval₂_const_mul (algebraMap K S) (fun j => P (ProjCoordinates.coords K (0 : Fin 3) j)) (c : S)
  have hlift :
      Away.lift (homogeneousSubmodule (Fin 3) K) f hf =
        Away.lift (homogeneousSubmodule (Fin 3) K) g hg :=
    Away.lift_eq_of_forall_mem g f c hScale (ProjCoordinates.lin K (0 : Fin 3)) hf hg
  refine ⟨hf, ?_⟩
  change Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule (Fin 3) K) f hf)) ≫
      Proj.awayι (homogeneousSubmodule (Fin 3) K) (X 0)
        (ProjCoordinates.lin K (0 : Fin 3)) Nat.zero_lt_one = ProjCoordinates.projective (0 : Fin 3) P
  rw [hlift]
  exact (ProjCoordinates.mk_projective (0 : Fin 3) P hg).symm

end
end EPI.Incidence.Coble.FirstNormalNativeLine
