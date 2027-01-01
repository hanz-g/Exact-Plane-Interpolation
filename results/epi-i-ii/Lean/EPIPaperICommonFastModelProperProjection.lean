import EPIPaperICommonFastModelGeneratingPair
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! I, §7.1. A proper pencil has finite affine algebras on the standard charts. Keep both coordinate sections. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}

section
/-! I, §7.1. Keep the actual pencil and its proper map to the projective line over the trait. -/
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped Matrix
variable {R : Type u} [CommRing R]

abbrev Axis := ULift.{u,0} (Fin 2)

abbrev graded (R : Type u) [CommRing R] :=
  MvPolynomial.homogeneousSubmodule Axis.{u} R

abbrev side (R : Type u) [CommRing R] (i : Fin 2) :=
  Proj.basicOpen (graded R) (MvPolynomial.X (R:=R) (ULift.up i))

/-- Two chosen sections. Retain the actual coordinate map, for computing
the pushforward on its two standard opens. -/
structure Pencil (L : InvertibleSheaf X) (U : X.Opens) where
  s : Axis.{u} → Γ(L.obj,⊤)
  cover : (⨆ i, L.obj.nonvanishingLocus (s i)) = ⊤
  first : L.obj.nonvanishingLocus (s (ULift.up 0)) = U

variable {L : InvertibleSheaf X} {U : X.Opens}

def Pencil.map (p : Pencil L U) (π : X ⟶ Spec (.of R)) : X ⟶ Proj (graded R) :=
  L.projectiveMap p.s ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom p.cover

theorem Pencil.above (p : Pencil L U) (π : X ⟶ Spec (.of R)) :
    p.map π ≫ Proj.toSpecCoeff (graded R) = π :=
  L.projectiveMap_appTop_toSpecCoeff p.s p.cover π

theorem Pencil.proper (p : Pencil L U) (π : X ⟶ Spec (.of R)) [IsProper π] :
    IsProper (p.map π) := by
  have : IsProper (p.map π ≫ Proj.toSpecCoeff (graded R)) := by rw [p.above];infer_instance
  exact IsProper.of_comp _ (Proj.toSpecCoeff (graded R))

theorem Pencil.open_eq (p : Pencil L U) (π : X ⟶ Spec (.of R)) (i : Fin 2) :
    p.map π ⁻¹ᵁ side R i = L.obj.nonvanishingLocus (p.s (ULift.up i)) :=
  L.projectiveMap_preimage_basicOpen p.s _ p.cover _

theorem choose_pencil (s t : Γ(L.obj,⊤)) (u : L.obj.nonvanishingLocus s = U)
    (k : L.obj.nonvanishingLocus s ⊔ L.obj.nonvanishingLocus t = ⊤) :
    Nonempty (Pencil L U) := by
  let p : Axis.{u} → Γ(L.obj,⊤) := fun i => (![s,t] : Fin 2 → Γ(L.obj,⊤)) i.down
  have a : (⨆ i, L.obj.nonvanishingLocus (p i)) = ⊤ := by
    refine top_unique (k.ge.trans (sup_le ?_ ?_))
    · exact le_iSup (fun i => L.obj.nonvanishingLocus (p i)) (ULift.up 0)
    exact le_iSup (fun i => L.obj.nonvanishingLocus (p i)) (ULift.up 1)
  exact ⟨p,a,u⟩
end

section
/-! I, §7.1. On each coordinate chart the affine comparison is proper, and the algebra is finite over the chart of the line. -/
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped Matrix
variable {R : Type u} [CommRing R]
variable {L : InvertibleSheaf X} {U : X.Opens}

theorem proper_affinization (f : X ⟶ Y) [IsProper f] {B : Y.Opens} (a : IsAffineOpen B) :
    IsProper (f ⁻¹ᵁ B).toSpecΓ := by
  have : IsAffine B.toScheme := a
  have : IsIso B.toSpecΓ := by unfold Scheme.Opens.toSpecΓ;infer_instance
  have : IsProper ((f ∣_ B) ≫ B.toSpecΓ) := inferInstance
  have : IsProper ((f ⁻¹ᵁ B).toSpecΓ ≫ Spec.map (f.app B)) := by
    rw [Scheme.Opens.toSpecΓ_naturality]
    infer_instance
  exact IsProper.of_comp _ (Spec.map (f.app B))

theorem side_affine (R : Type u) [CommRing R] (i : Fin 2) :
    IsAffineOpen (side R i) :=
  Proj.isAffineOpen_basicOpen (graded R) (MvPolynomial.X (R:=R) (ULift.up i))
    (MvPolynomial.X_mem_homogeneousSubmodule _) Nat.one_pos

theorem Pencil.finite_chart (p : Pencil L U) (π : X ⟶ Spec (.of R))
    [IsProper π] [IsNoetherianRing R] (i : Fin 2) :
    ((p.map π).app (side R i)).hom.Finite ∧
      IsProper (p.map π ⁻¹ᵁ side R i).toSpecΓ := by
  have := p.proper π
  have : IsLocallyNoetherian (Proj (graded R)) :=
    LocallyOfFiniteType.isLocallyNoetherian (Proj.toSpecCoeff (graded R))
  exact ⟨(p.map π).finite_app_of_isProper (side_affine R i),
    proper_affinization _ (side_affine R i)⟩

theorem Pencil.chart_at_mark (p : Pencil L U) (π : X ⟶ Spec (.of R)) [IsProper π] :
    IsProper U.toSpecΓ := by
  have := p.proper π
  have t : p.map π ⁻¹ᵁ side R 0 = U := (p.open_eq π 0).trans p.first
  rw [← t]
  exact proper_affinization _ (side_affine R 0)
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
