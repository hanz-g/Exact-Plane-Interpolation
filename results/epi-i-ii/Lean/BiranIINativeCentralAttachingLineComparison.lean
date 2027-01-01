import BiranIINativeCentralSeamActualLineTransport
import BiranIINativeSelectedAttachingTargetComparison

/-! Rigid statement of the genuine retained-label attaching line comparison.
The source scheme, actual closed map, same ground, line and degree are all
explicit. The two proofs only consume the already checked local target and
actual central/local transport, with no geometric or cohomology hypotheses added. -/
namespace BiranII.NativeCentralAttachingLineComparison
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII.NativeCentralSeamActualLineTransport
open BiranII.NativeSelectedAttachingTargetComparison
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "GL" => (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)

def RetainedAttachingLineComparison
    {X Q : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k)) (j : Q ⟶ X)
    (M : X.Modules) (d : ℕ) : Prop :=
  ∃ e : Q ≅ Proj GL,
    e.hom ≫ Proj.toSpecCoeff (R := k) GL = j ≫ rX ∧
    Nonempty ((pullback j).obj M ≅
      (pullback e.hom).obj (Proj.twistingSheaf GL (d : ℤ)))

theorem actual_native_selected_attaching_ground_line_from_target
    {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k))
    (rE : E ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E) (w : E ⟶ Proj GP)
    (hB : b ≫ rE = rB) (hW : w ≫ Proj.toSpecCoeff (R := k) GP = rE)
    (D H : B.IdealSheafData) (L : B.Modules) (d : ℕ)
    (hT : NativeAttachingTargetComparison k rB b w D H L d) :
    RetainedAttachingLineComparison k rB D.subschemeι L d := by
  obtain ⟨eLoc,hRead,_hUnit,⟨eTrace⟩,_hDim⟩ := hT
  exact ⟨eLoc,actual_native_local_attaching_target_ground k rB rE b w hB hW D eLoc hRead,⟨eTrace⟩⟩

theorem actual_native_central_attaching_line_comparison_transport
    {X B R Q : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    (rB : B ⟶ Spec (CommRingCat.of k)) (j : Q ⟶ X) (g : B ⟶ X) (n : R ⟶ B)
    (eR : R ≅ Q) (hR : eR.hom ≫ j = n ≫ g) (hG : g ≫ rX = rB)
    (M : X.Modules) (L : B.Modules) (eL : (pullback g).obj M ≅ L) (d : ℕ)
    (hT : RetainedAttachingLineComparison k rB n L d) :
    RetainedAttachingLineComparison k rX j M d := by
  obtain ⟨eLoc,hLoc,⟨eTrace⟩⟩ := hT
  have hRGround : eR.hom ≫ j ≫ rX = n ≫ rB := by
    calc
      _ = (eR.hom ≫ j) ≫ rX := (Category.assoc _ _ _).symm
      _ = (n ≫ g) ≫ rX := congrArg (fun m => m ≫ rX) hR
      _ = n ≫ (g ≫ rX) := Category.assoc _ _ _
      _ = _ := congrArg (n ≫ ·) hG
  exact ⟨eR.symm ≪≫ eLoc,
    actual_native_central_seam_iso_ground_via_local j n rX rB
      (Proj.toSpecCoeff (R := k) GL) eR eLoc hRGround hLoc,
    ⟨nativeCentralSeamLineIsoViaLocal j g n eR hR M L eL eLoc
      (Proj.twistingSheaf GL (d : ℤ)) eTrace⟩⟩

end
end BiranII.NativeCentralAttachingLineComparison
