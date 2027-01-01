import EPIPaperIScalarGlobalProjection
import EPIPaperICommonGermAtCrossing

/-! All projected sections are linear simultaneously over the field of the marks. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V W T D : X.Modules} {U O : X.Opens} {m : ℕ}
variable {M L P : InvertibleSheaf X}

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar (pair pair_change pair_smul pair_add map_pair)
variable {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}
variable {C A : Chart j q L.obj}

variable [V.IsQuasicoherent] (h : (ShortComplex.mk j q z).ShortExact)
    (g : V ⟶ P.obj)

variable {K S : Type u} [Field K] [Field S] [Algebra K S] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData}


abbrev scalarSections (P M L : InvertibleSheaf X) (m : ℕ) :=
  ∀ i : Fin (m+1), Γ((scalarLine P M L m i.val).obj,⊤)

variable (K) in
def projections (m : ℕ) (L : InvertibleSheaf X) :
    Γ(symPow V m ⊗ L.obj,⊤) →ₗ[K] scalarSections P M L m where
  toFun s i := scalarSection h g s i
  map_add' s t := funext (scalar_add h g s t)
  map_smul' r s := funext (scalar_smul h g s (baseRingToGlobalSections K X r))

omit [V.IsQuasicoherent] in
theorem first_nonzero (v : Mono (j ≫ g)) (C : Chart j q L.obj)
    (p : LineFrame P.obj C.domain) [Nonempty C.domain] :
    p.valueOf g (C.pair false) ≠ 0 := by
  intro k
  have u := p.valueOf_eq g (C.pair false)
  rw [k,zero_smul,← C.good.includes] at u
  have w : (j ≫ g).app C.domain (unitFrame _).section₀ = 0 := u
  have t := (ModuleCat.mono_iff_injective _).mp ((sectionsFunctor C.domain).map_mono (j ≫ g))
  have z : (unitFrame C.domain).section₀ = 0 :=
    t (w.trans (map_zero ((sectionsFunctor C.domain).map (j ≫ g)).hom).symm)
  exact (one_ne_zero : (1 : Γ(X,C.domain)) ≠ 0) z

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
