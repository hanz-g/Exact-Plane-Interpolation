import BiranIINativeAffineMarkParameterRing
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! Reindex the actual selected finite label roster by an equivalence.
The actual coproduct ring and its actual parameter points are preserved
with the literal original factor inclusions. This permits use of the
ordered finite scheme power without changing any marked point. -/
namespace BiranII.NativeParameterRosterReindex
open CategoryTheory CategoryTheory.Limits
open BiranII.NativeAffineMarkParameterRing
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [CommRing k] {I J : Type u}

def parameterReindex (A : I → CommAlgCat.{u} k) (e : J ≃ I) :
    parameterRing (A ∘ e) ≃ₐ[k] parameterRing A :=
  CommAlgCat.algEquivOfIso (Sigma.reindex e A)

theorem parameterReindex_inclusion (A : I → CommAlgCat.{u} k) (e : J ≃ I)
    (i : J) (x : A (e i)) :
    parameterReindex A e (parameterInclusion (A ∘ e) i x) =
      parameterInclusion A (e i) x :=
  AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (Sigma.ι_reindex_hom e A i)) x

theorem actual_parameterPoint_reindex {F : Type u} [CommRing F] [Algebra k F]
    (A : I → CommAlgCat.{u} k) (e : J ≃ I) (q : ∀ i, A i →ₐ[k] F)
    (d : parameterRing (A ∘ e)) :
    parameterPoint A q (parameterReindex A e d) =
      parameterPoint (A ∘ e) (fun i => q (e i)) d := by
  let P := (parameterPoint A q).comp (parameterReindex A e).toAlgHom
  have hP : P = parameterPoint (A ∘ e) (fun i => q (e i)) := by
    apply parameterPoint_unique
    intro i x
    change parameterPoint A q (parameterReindex A e (parameterInclusion (A ∘ e) i x)) = _
    rw [parameterReindex_inclusion,parameterPoint_inclusion]
  exact AlgHom.congr_fun hP d

theorem actual_parameterPoint_original_roster {F : Type u} [CommRing F] [Algebra k F]
    (A : I → CommAlgCat.{u} k) (e : J ≃ I)
    (q : ∀ i, (A ∘ e) i →ₐ[k] F) (δ : parameterRing A) :
    ∃ Q : ∀ i, A i →ₐ[k] F,
      (∀ i, Q (e i) = q i) ∧
      parameterPoint A Q δ = parameterPoint (A ∘ e) q ((parameterReindex A e).symm δ) := by
  let E := parameterReindex A e
  let R := (parameterPoint (A ∘ e) q).comp E.symm.toAlgHom
  let Q (i : I) := R.comp (parameterInclusion A i)
  have hR : R = parameterPoint A Q := parameterPoint_unique A Q R (fun _ _ => rfl)
  refine ⟨Q,?_,(AlgHom.congr_fun hR δ).symm⟩
  intro i
  apply AlgHom.ext
  intro x
  change parameterPoint (A ∘ e) q (E.symm (parameterInclusion A (e i) x)) = q i x
  rw [← parameterReindex_inclusion A e i x]
  change parameterPoint (A ∘ e) q (E.symm (E (parameterInclusion (A ∘ e) i x))) = q i x
  rw [E.symm_apply_apply,parameterPoint_inclusion]

end
end BiranII.NativeParameterRosterReindex
