import EPIPaperISexticOriginalSourceCoefficientGlobal
import Mathlib.FieldTheory.RatFunc.Basic

/-! The rational function parameter is induced by each actual standard
chart of the original binary Proj. Its polynomial and fraction readbacks
use precisely the original structure sheaf and its generic germ. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite HomogeneousLocalization
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev P := Proj (grade K)

abbrev originalBinaryProjParameterOpen (i : Fin 2) : (P K).Opens :=
  Proj.basicOpen (grade K) (MvPolynomial.X i)

private theorem originalBinaryProjParameter_degree (i : Fin 2) :
    MvPolynomial.X i ∈ grade K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i)

private instance originalBinaryProjParameter_nonempty (i : Fin 2) :
    Nonempty (originalBinaryProjParameterOpen K i) := by
  let B := CommRingCat.of (Std K (Fin 2) i)
  let b := literalOriginalSourceStandardRingIso K i
  let _ : IsDomain B := Function.Injective.isDomain b.symm.toRingHom b.symm.injective
  let x : Spec B := (⊥ : PrimeSpectrum B)
  let j := literalOriginalSourceStandardInclusion K i
  have hx : j x ∈ j.opensRange := Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩
  have e : j.opensRange = originalBinaryProjParameterOpen K i :=
    literalOriginalSourceStandard_opensRange K i
  exact ⟨⟨j x, (congrArg (fun U : (P K).Opens => j x ∈ U) e).mp hx⟩⟩

theorem originalBinaryProjParameter_hasGeneric (i : Fin 2) :
    genericPoint (P K) ∈ originalBinaryProjParameterOpen K i := by
  let U := originalBinaryProjParameterOpen K i
  obtain ⟨x⟩ : Nonempty U := inferInstance
  exact ((genericPoint_spec (P K)).mem_open_set_iff U.isOpen).mpr
    ⟨x.val, ⟨Set.mem_univ x.val, x.property⟩⟩

def originalBinaryProjPolynomialSectionsIso (i : Fin 2) :
    CommRingCat.of K[X] ≅ Γ(P K, originalBinaryProjParameterOpen K i) :=
  (literalOriginalSourceStandardRingIso K i).toRingEquiv.toCommRingCatIso ≪≫
    Proj.basicOpenIsoAway (grade K) (MvPolynomial.X i)
      (originalBinaryProjParameter_degree K i) Nat.zero_lt_one

private theorem originalBinaryProjParameter_affine (i : Fin 2) :
    IsAffineOpen (originalBinaryProjParameterOpen K i) :=
  Proj.isAffineOpen_basicOpen (grade K) (MvPolynomial.X i)
    (originalBinaryProjParameter_degree K i) Nat.zero_lt_one

def originalBinaryProjRatFuncEquiv (i : Fin 2) : RatFunc K ≃+* (P K).functionField := by
  let U := originalBinaryProjParameterOpen K i
  let _ : IsFractionRing Γ(P K, U) (P K).functionField :=
    functionField_isFractionRing_of_isAffineOpen (P K) U (originalBinaryProjParameter_affine K i)
  exact IsFractionRing.ringEquivOfRingEquiv
    (originalBinaryProjPolynomialSectionsIso K i).commRingCatIsoToRingEquiv

set_option backward.isDefEq.respectTransparency false in
theorem originalBinaryProjRatFuncEquiv_polynomial (i : Fin 2) (p : K[X]) :
    originalBinaryProjRatFuncEquiv K i (algebraMap K[X] (RatFunc K) p) =
      (P K).presheaf.germ (originalBinaryProjParameterOpen K i)
        (genericPoint (P K)) (originalBinaryProjParameter_hasGeneric K i)
        ((originalBinaryProjPolynomialSectionsIso K i).hom p) := by
  let U := originalBinaryProjParameterOpen K i
  let _ : IsFractionRing Γ(P K, U) (P K).functionField :=
    functionField_isFractionRing_of_isAffineOpen (P K) U (originalBinaryProjParameter_affine K i)
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (originalBinaryProjPolynomialSectionsIso K i).commRingCatIsoToRingEquiv p

end EPIPaperISexticProj
