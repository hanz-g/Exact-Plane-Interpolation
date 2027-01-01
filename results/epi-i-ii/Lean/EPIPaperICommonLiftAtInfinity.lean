import EPIPaperICommonLiftPlaneSection

/-! At infinity extend by reading the same homogeneous section against the other frame. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {d : ℕ}

variable {X Y Z : Scheme.{u}} {U V : X.Opens} {O P : Y.Opens}

variable (g : X ⟶ PlaneProj R) (a : U ≤ g ⁻¹ᵁ face R 0)
  {i : Fin 3} (b : V ≤ g ⁻¹ᵁ face R i) (l : U ⟶ V)


theorem pull_restrict {g : X ⟶ Y} {M : Y.Modules} (e : LineFrame M O)
    (p : V ≤ g ⁻¹ᵁ O) (l : U ⟶ V) :
    ((e.over g p).restrict l).section₀ = (e.over g (l.le.trans p)).section₀ :=
  g.presheaf_map_pullbackSectionsLE M O V p l e.section₀

theorem global_cut {M : X.Modules} (s : Γ(M,⊤)) (l : U ⟶ V) :
    M.presheaf.map l.op (M.presheaf.map V.leTop.op s) =
      M.presheaf.map U.leTop.op s :=
  (ConcreteCategory.congr_hom (M.presheaf.map_comp V.leTop.op l.op) s).symm

include b in
theorem read_other (F : planeGrading R d) :
    ∃ x : Γ(X,V), affineRing g a (Hartogs.value F) =
      baseMap l x * atOpen g a (ratio R i) ^ d := by
  let e := (coordinateFrame R i d).over g b
  let M := (pullback g).obj (Twist R (d : ℤ))
  let s : Γ(M,⊤) := g.pullbackSections (Twist R (d : ℤ)) ⊤ (originalAmbientFormsEquiv R d F)
  obtain ⟨x,hx⟩ := e.at_self.surjective (M.presheaf.map V.leTop.op s)
  change x • e.section₀ = _ at hx
  have v : baseMap l x • (e.restrict l).section₀ =
      affineRing g a (Hartogs.value F) • ((coordinateFrame R 0 d).over g a).section₀ :=
    (M.map_smul l x e.section₀).symm.trans ((congrArg (M.presheaf.map l.op) hx).trans
      ((global_cut (M:=M) s l).trans (front_value g a F)))
  unfold e at v
  rw [pull_restrict,change_on g a] at v
  exact ⟨x,((coordinateFrame R 0 d).over g a).at_self.injective
    (v.symm.trans (mul_smul _ _ _).symm)⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
