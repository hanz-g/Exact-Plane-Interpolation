import BiranIIOriginalPointedEtaleParameterReadback
import BiranIIOriginalCommonPointedGraphAlgCoefficient
import BiranIIOriginalFirstGluedRelativeGraphSection

/-! One actual common affine ring from the pointed étale graph, with
one canonical k-algebra structure, common regular parameter and all
original coefficient maps as k-algebra homomorphisms. The same literal
raw ring maps and same marked residue are retained. -/
namespace BiranII.OriginalCommonGraphParameterAlgRoster
open AlgebraicGeometry CategoryTheory
open BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalPointedEtaleParameterReadback BiranII.OriginalCommonPointedGraphAlgCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {k R : Type u} [Field k] [CommRing R] {ι : Type v}
variable (A : ι → Type u) [∀ a, CommRing (A a)] [∀ a, Algebra k (A a)]
theorem actual_original_common_graph_parameter_alg_roster
    (β : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of R)
    (hβ : Etale (Spec.map β)) (r : CommRingCat.of R ⟶ CommRingCat.of k)
    (hr : β ≫ r = CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))
    (coord : ∀ a, MvPolynomial (Fin 2) k →ₐ[k] A a)
    (rho : ∀ a, A a →ₐ[k] k) (dir : ι → Fin 2 → k)
    (b : ∀ a, CommRingCat.of (A a) ⟶ CommRingCat.of R)
    (hComp : ∀ a, CommRingCat.ofHom (coord a).toRingHom ≫ b a =
      CommRingCat.ofHom (coordinateGraphRing (dir a)) ≫ β)
    (hLabel : ∀ a, b a ≫ r = CommRingCat.ofHom (rho a).toRingHom) :
    let _ : Algebra k R := (β.hom.comp Polynomial.C).toAlgebra
    let t : R := β.hom Polynomial.X
    Spec.map β = originalGluedCommonParameter (k := k) t ∧
      Etale (originalGluedCommonParameter (k := k) t) ∧
      IsLeftRegular t ∧
      Spec.map r ≫ originalGluedCommonParameter (k := k) t = parameterZero (k := k) ∧
      (∀ c : k, r.hom (algebraMap k R c) = c) ∧
      ∃ b' : ∀ a, A a →ₐ[k] R,
        (∀ a, (b' a).toRingHom = (b a).hom) ∧
        (∀ a, r.hom.comp (b' a).toRingHom = (rho a).toRingHom) ∧
        ∀ a j, b' a (coord a (MvPolynomial.X j)) = t * algebraMap k R (dir a j) := by
  intro inst t
  let _ : Algebra k R := inst
  have hβr : r.hom.comp β.hom = Polynomial.evalRingHom (0 : k) :=
    RingHom.ext (ConcreteCategory.congr_hom hr)
  obtain ⟨hRead,hReg,hZero,hScalar⟩ := actual_etale_polynomial_parameter_readback
    β.hom hβ r.hom hβr
  have hComp' (a : ι) : (b a).hom.comp (coord a).toRingHom =
      β.hom.comp (coordinateGraphRing (dir a)) :=
    RingHom.ext (ConcreteCategory.congr_hom (hComp a))
  have hLabel' (a : ι) : r.hom.comp (b a).hom = (rho a).toRingHom :=
    RingHom.ext (ConcreteCategory.congr_hom (hLabel a))
  have H (a : ι) := actual_original_common_pointed_graph_alg_coefficient
    β.hom r.hom (b a).hom (coord a) (rho a) (dir a) (hComp' a) (hLabel' a)
  let b' (a : ι) : A a →ₐ[k] R := Classical.choose (H a)
  have hb (a : ι) := Classical.choose_spec (H a)
  have hMu : Spec.map β = originalGluedCommonParameter (k := k) t := by
    change Spec.map (CommRingCat.ofHom β.hom) =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k R) t))
    rw [hRead]
  exact ⟨hMu,hMu ▸ hβ,hReg,hZero,hScalar,b',fun a => (hb a).1,
      fun a => (hb a).2.1,fun a => (hb a).2.2⟩

end
end BiranII.OriginalCommonGraphParameterAlgRoster
