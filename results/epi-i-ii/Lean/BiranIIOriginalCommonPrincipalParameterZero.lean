import BiranIIOriginalPrincipalRatioGraph
import BiranIISurjectiveKernelSquare
import BiranIIOriginalFirstGluedRelativeGraphSection
import BiranIIOriginalPointedCoordinateGraph
import Mathlib.RingTheory.Polynomial.Ideal

namespace BiranII.OriginalCommonPrincipalParameterZero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPrincipalRatioGraph BiranII.SurjectiveKernelSquare
open BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalPointedCoordinateGraph

set_option autoImplicit false
noncomputable section
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

theorem actual_original_common_principal_parameter_zero_cartesian
    (t : R) (E : (Spec (CommRingCat.of R)).Opens) [IsAffine E.toScheme] :
    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    let J : Ideal C := Ideal.span ({uE t} : Set C)
    let K : CommRingCat.{u} := CommRingCat.of (C ⧸ J)
    let j : C ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk J)
    let g : CommRingCat.of k ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
        ((Ideal.Quotient.mk J).comp (uE.comp (algebraMap k R)))
    IsPullback (Spec.map j ≫ E.toScheme.isoSpec.inv) (Spec.map g)
      (E.ι ≫ originalGluedCommonParameter (k := k) t) (parameterZero (k := k)) := by
  intro C uE J K j g
  let i : Polynomial k →+* k := Polynomial.evalRingHom 0
  let f₀ : Polynomial k →+* R := Polynomial.eval₂RingHom (algebraMap k R) t
  let f : Polynomial k →+* C := uE.comp f₀
  let q : C →+* K := Ideal.Quotient.mk J
  let b : k →+* K := q.comp (uE.comp (algebraMap k R))
  let F : CommRingCat.of (Polynomial k) ⟶ C :=
    ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of (Polynomial k)) (Y := C) f
  let iCat : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of k := CommRingCat.ofHom i
  have hfX : f Polynomial.X = uE t := by
    change uE (Polynomial.eval₂ (algebraMap k R) t Polynomial.X) = _
    rw [Polynomial.eval₂_X]
  have hc : q.comp f = b.comp i := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [q, f, f₀, i, b]
    · change q (f Polynomial.X) = b (Polynomial.eval (0 : k) Polynomial.X)
      rw [hfX, Polynomial.eval_X, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (uE t))
  have hiKer : RingHom.ker i = Ideal.span ({Polynomial.X} : Set (Polynomial k)) := by
    simpa [i] using Polynomial.ker_evalRingHom (0 : k)
  have hk : (RingHom.ker i).map f = RingHom.ker q := by
    change (RingHom.ker i).map f = RingHom.ker (Ideal.Quotient.mk J)
    rw [hiKer, Ideal.map_span, Set.image_singleton, hfX, Ideal.mk_ker]
  have hP : IsPushout F iCat j g :=
    isPushout_of_surjective_ker_map f i q b
      (Polynomial.eval_surjective (0 : k)) Ideal.Quotient.mk_surjective hc hk
  have raw : IsPullback (Spec.map j) (Spec.map g) (Spec.map F) (Spec.map iCat) :=
    isPullback_SpecMap_of_isPushout F iCat j g hP
  have hpar : Spec.map F =
      E.toScheme.isoSpec.inv ≫ E.ι ≫ originalGluedCommonParameter (k := k) t := by
    change Spec.map ((CommRingCat.ofHom f₀) ≫ originalPrincipalRatioCoeff E) =
      E.toScheme.isoSpec.inv ≫ E.ι ≫ Spec.map (CommRingCat.ofHom f₀)
    rw [Spec.map_comp, actual_original_principal_ratio_coeff_readback, Category.assoc]
  refine raw.of_iso' (Iso.refl _) E.toScheme.isoSpec (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [Category.assoc]
  · simp
  · rw [hpar]
    simp
  · change (𝟙 _) ≫ parameterZero (k := k) = parameterZero (k := k) ≫ 𝟙 _
    simp

end
end BiranII.OriginalCommonPrincipalParameterZero
