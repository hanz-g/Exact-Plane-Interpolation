/-
Portions adapted from TauCeti.AlgebraicGeometry.Blowup.Cohomology.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The local hypothesis here allows disjoint centres and arbitrary regular pairs.
-/
import TauCeti.AlgebraicGeometry.Blowup.Cohomology
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion

namespace EPI.Incidence.Coble.CentreCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingTheory.Sequence reesAlgebra
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry nonZeroDivisors
noncomputable section
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {I : X.IdealSheafData}

def Pairs (I : X.IdealSheafData) : Prop :=
  ∀ z : X, I.stalkIdeal z = ⊤ ∨
    ∃ a b : X.presheaf.stalk z, Ideal.span {a,b} = I.stalkIdeal z ∧
      IsWeaklyRegular (X.presheaf.stalk z) [a,b] ∧ b ∈ (X.presheaf.stalk z)⁰

theorem at_open (p : Pairs I) {U : X.Opens} (h : IsAffineOpen U) (z : U) :
    letI := X.presheaf.algebra_section_stalk z
    let A := X.presheaf.stalk z
    let J := (I.ideal ⟨U,h⟩).map (algebraMap Γ(X,U) A)
    J = ⊤ ∨ ∃ a b : A, Ideal.span {a,b} = J ∧ IsWeaklyRegular A [a,b] ∧ b ∈ A⁰ := by
  have t := p z
  rw [stalkIdeal_eq_map I ⟨U,h⟩ _ z.property] at t
  exact t

def Good {R : Type u} [CommRing R] (J : Ideal R) : Prop :=
  Function.Bijective (Proj.toSpecCoeff (grade J)).appTop ∧
    ∀ n : ℕ, 0 < n → Subsingleton (Cohomology (SheafOfModules.unit
        (Proj (grade J)).ringCatSheaf) n)

theorem good {R : Type u} [CommRing R] (J : Ideal R) (A : PrimeSpectrum R → Type u)
    [∀ P, CommRing (A P)] [∀ P, Algebra R (A P)] [∀ P, IsLocalization P.asIdeal.primeCompl (A P)]
    (fg : J.FG) (loc : ∀ P, J.map (algebraMap R (A P)) = ⊤ ∨
      ∃ a b : A P, Ideal.span {a,b} = J.map (algebraMap R (A P)) ∧
        IsWeaklyRegular (A P) [a,b] ∧ b ∈ (A P)⁰) : Good J := by
  refine ⟨bijective_appTop_affineBlowup J A fg loc,
    subsingleton_cohomology_affineBlowup J A fg ?_⟩
  intro P
  rcases loc P with t|⟨a,b,e,_⟩
  · exact ⟨1,1,(by simp : Ideal.span {(1 : A P),1} = ⊤).trans t.symm⟩
  · exact ⟨a,b,e⟩

theorem affine [IsLocallyNoetherian X] (p : Pairs I) {U : X.Opens} (h : IsAffineOpen U) :
    Good (I.ideal ⟨U,h⟩) := by
  let z (P : PrimeSpectrum Γ(X,U)) : U :=
    ⟨h.fromSpec P,h.range_fromSpec.subset (Set.mem_range_self P)⟩
  let A (P : PrimeSpectrum Γ(X,U)) : Type u := X.presheaf.stalk (z P)
  let (P : PrimeSpectrum Γ(X,U)) : Algebra Γ(X,U) (A P) :=
    X.presheaf.algebra_section_stalk (z P)
  have (P : PrimeSpectrum Γ(X,U)) : IsLocalization P.asIdeal.primeCompl (A P) :=
    h.isLocalization_stalk' P (z P).property
  have := IsLocallyNoetherian.component_noetherian (X := X) ⟨U,h⟩
  let J := I.ideal ⟨U,h⟩
  have fg : J.FG := IsNoetherian.noetherian _
  have loc (P : PrimeSpectrum Γ(X,U)) := at_open p h (z P)
  exact good J A fg loc

end
end EPI.Incidence.Coble.CentreCohomology
