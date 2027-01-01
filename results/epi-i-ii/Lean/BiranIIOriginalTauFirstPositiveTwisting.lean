import BiranIIOriginalTauFirstPlaneLabels
import EPIActualPositiveProjTwistingAdjoint
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! The very same actual label-renaming morphism carries O(n) for
nonnegative n to O(n). Use the official Proj twisting adjoint along
the graded rename and the literal degree-one variable cover. -/
namespace BiranII.OriginalTauFirstPositiveTwisting
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules BiranII.OriginalLabelledProjectiveSpace
open BiranII.OriginalTauFirstPlaneLabels
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_tau_first_positive_twisting_rename
    (k : Type u) [CommRing k] (n : ℕ) :
    let G := MvPolynomial.homogeneousSubmodule (Fin 3) k
    let H := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let L := Proj.twistingSheaf G (n : ℤ)
    let T := Proj.twistingSheaf H (n : ℤ)
    ∃ e : (pullback (tauFirstPlaneIso k).hom).obj L ≅ T,
      ∀ F : G n, e.hom.app ⊤
        (((pullbackPushforwardAdjunction (tauFirstPlaneIso k).hom).unit.app L).app ⊤
          (Proj.toTwistingSheaf G (rfl : (n : ℤ) = n) ⊤ F)) =
        Proj.toTwistingSheaf H (rfl : (n : ℤ) = n) ⊤
          ⟨MvPolynomial.rename tauFirstPlaneLabelEquiv.symm F.val,
            (labelledProjectiveRename k tauFirstPlaneLabelEquiv.symm).map_mem F.property⟩ := by
  intro G H L T
  let ρ : G →+*ᵍ H := labelledProjectiveRename k tauFirstPlaneLabelEquiv.symm
  have hs : Function.Surjective ρ :=
    (MvPolynomial.renameEquiv k tauFirstPlaneLabelEquiv.symm).surjective
  let hp : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map ρ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective ρ hs
  have hEq : (tauFirstPlaneIso k).hom = Proj.map ρ hp := by
    change (labelledProjectiveIso k tauFirstPlaneLabelEquiv).hom = Proj.map ρ hp
    exact labelled_projective_iso_hom k tauFirstPlaneLabelEquiv hp
  let s : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
  have hdeg (i : Fin 3) : s i ∈ G 1 := MvPolynomial.X_mem_homogeneousSubmodule i
  have hCover : (⨆ i, Proj.basicOpen G (s i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G s (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  let _ : IsIso (Proj.actualPositiveTwistingArrow ρ hp n) :=
    Proj.actual_positive_twisting_arrow_isIso_of_degree_one_cover ρ hp n s hdeg hCover
  rw [hEq]
  let f := Proj.map ρ hp
  let e : (pullback f).obj L ≅ T := asIso (Proj.actualPositiveTwistingArrow ρ hp n)
  refine ⟨e,?_⟩
  intro F
  let A := pullbackPushforwardAdjunction f
  let g := Proj.twistingSheafMap ρ hp (n : ℤ)
  have hm : A.unit.app L ≫ (pushforward f).map e.hom = g :=
    (A.homEquiv_unit L T e.hom).symm.trans ((A.homEquiv L T).apply_symm_apply g)
  let sF := Proj.toTwistingSheaf G (rfl : (n : ℤ) = n) ⊤ F
  have h := congrArg (fun t : L ⟶ (pushforward f).obj T => t.app ⊤ sF) hm
  change e.hom.app ⊤ ((A.unit.app L).app ⊤ sF) = g.app ⊤ sF at h
  exact h.trans (Proj.twistingSheafMap_app_toTwistingSheaf ρ hp ⊤ (rfl : (n : ℤ) = n) F)

end
end BiranII.OriginalTauFirstPositiveTwisting
