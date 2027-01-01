import BiranIIOriginalPointedCoordinateGraph
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree

namespace BiranII.OriginalPointedEtaleParameterReadback
open AlgebraicGeometry CategoryTheory
open BiranII.OriginalPointedCoordinateGraph
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k R : Type u} [Field k] [CommRing R]

theorem actual_etale_polynomial_parameter_readback
    (β : Polynomial k →+* R) (hβ : Etale (Spec.map (CommRingCat.ofHom β)))
    (r : R →+* k) (hr : r.comp β = Polynomial.evalRingHom (0 : k)) :
    let _ : Algebra k R := (β.comp Polynomial.C).toAlgebra
    let t := β Polynomial.X
    β = Polynomial.eval₂RingHom (algebraMap k R) t ∧
    IsLeftRegular t ∧
    Spec.map (CommRingCat.ofHom r) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k R) t)) =
      parameterZero (k := k) ∧
    ∀ c : k, r (algebraMap k R c) = c := by
  intro inst t
  let _ : Algebra k R := inst
  have hEq : β = Polynomial.eval₂RingHom (algebraMap k R) t := by
    apply Polynomial.ringHom_ext
    · intro c
      exact (Polynomial.eval₂_C (algebraMap k R) t).symm
    · exact (Polynomial.eval₂_X (algebraMap k R) t).symm
  have hReg : IsLeftRegular t := by
    let _ : Algebra (Polynomial k) R := β.toAlgebra
    have hf : Flat (Spec.map (CommRingCat.ofHom β)) :=
      (Etale.iff_flat_and_formallyUnramified.mp hβ).1
    have hfRing : β.Flat := Flat.SpecMap_iff.mp hf
    let _ : Module.Flat (Polynomial k) R := RingHom.flat_algebraMap_iff.mp hfRing
    have hsmul : IsSMulRegular R (Polynomial.X : Polynomial k) :=
      Module.Flat.isSMulRegular_of_isRegular Polynomial.isRegular_X
    change Function.Injective (fun x : R => β Polynomial.X * x)
    simpa only [IsSMulRegular,Algebra.smul_def,RingHom.algebraMap_toAlgebra] using hsmul
  refine ⟨hEq,hReg,?_,?_⟩
  · (rw [← hEq,← Spec.map_comp,← CommRingCat.ofHom_comp,hr]; rfl)
  · intro c
    change r (β (Polynomial.C c)) = c
    have h := congrArg (fun f : Polynomial k →+* k => f (Polynomial.C c)) hr
    change r (β (Polynomial.C c)) = Polynomial.eval 0 (Polynomial.C c) at h
    simpa only [Polynomial.eval_C] using h
end
end BiranII.OriginalPointedEtaleParameterReadback
