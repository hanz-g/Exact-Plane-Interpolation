import EPIPaperICommonSymmetricCoordinates
import EPIPaperICommonSymmetricBasis
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact

/-! Adapted presentations of an actual extension on an affine open trivializing its two end lines. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules} [D.IsQuasicoherent] [W.IsQuasicoherent]
variable {U O : X.Opens} {m : ℕ}

variable {j : D ⟶ V} {q : V ⟶ W} {z : j ≫ q = 0}

structure Adapted (j : D ⟶ V) (q : V ⟶ W) (e : LineFrame D U) (b : Pair V U) : Prop where
  includes : j.app U e.section₀ = b false
  projects : ∃ w : LineFrame W U, q.app U (b true) = w.section₀
  onto : Function.Surjective ((sectionsFunctor U).map q).hom
  kernel : LinearMap.ker ((sectionsFunctor U).map q).hom = Submodule.span Γ(X,U) {b false}

theorem LineFrame.at_self (e : LineFrame T U) :
    Function.Bijective fun a : Γ(X,U) => a • e.section₀ := by
  simpa using e.frame U (𝟙 U)

theorem adapted (h : (ShortComplex.mk j q z).ShortExact) (a : IsAffineOpen U)
    (e : LineFrame D U) (w : LineFrame W U) (s : Γ(V,U)) (k : q.app U s = w.section₀) :
    ∃ b : Pair V U, Adapted j q e b ∧ b true = s := by
  have t := shortExact_map_sectionsFunctor h a
  let J := ((sectionsFunctor U).map j).hom
  let Q := ((sectionsFunctor U).map q).hom
  have ex : Function.Exact J Q :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp t.exact
  have c : Function.Bijective fun r : Γ(X,U) => r • Q s := by
    have r : Q s = w.section₀ := k
    rw [r]
    exact w.at_self
  obtain ⟨b,u,v⟩ := basis_of_row J Q t.moduleCat_injective_f ex e.section₀ s e.at_self c
  refine ⟨b,⟨u.symm,⟨w,?_⟩,t.moduleCat_surjective_g,?_⟩,v⟩
  · exact (congrArg (q.app U) v).trans k
  rw [u]
  ext x
  change Q x = 0 ↔ x ∈ Submodule.span Γ(X,U) {J e.section₀}
  rw [ex x,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨r,rfl⟩ := e.at_self.2 y
    exact ⟨r,(J.map_smul r _).symm⟩
  rintro ⟨r,rfl⟩
  exact ⟨r • e.section₀,J.map_smul r _⟩

theorem adapted_exists (h : (ShortComplex.mk j q z).ShortExact) (a : IsAffineOpen U)
    (e : LineFrame D U) (w : LineFrame W U) :
    ∃ b : Pair V U, Adapted j q e b := by
  obtain ⟨s,l⟩ := (shortExact_map_sectionsFunctor h a).moduleCat_surjective_g w.section₀
  obtain ⟨b,r,_⟩ := adapted h a e w s l
  exact ⟨b,r⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
