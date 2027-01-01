import BiranIIVanishing
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The affine input for the exterior centre, over its original field.
A maximal ideal on the finite-type affine chart gives a unique K-mark.
No smoothness, characteristic zero or choice of coordinates is used. -/
namespace BiranII
universe u
noncomputable section
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

theorem mark_ideal_maximal (z : A →ₐ[K] K) : (atPoint z).IsMaximal := by
  refine RingHom.ker_isMaximal_of_surjective z.toRingHom ?_
  intro r
  exact ⟨algebraMap K A r, by change z _ = _; simp⟩

theorem mark_ideal_injective :
    Function.Injective (fun p : A →ₐ[K] K => atPoint p) := by
  intro a b h
  change atPoint a = atPoint b at h
  apply AlgHom.ext
  intro t
  have e : t - algebraMap K A (b t) ∈ atPoint b := (mem_atPoint b).mpr (by simp)
  rw [← h, mem_atPoint, map_sub, a.commutes, Algebra.algebraMap_self_apply] at e
  exact sub_eq_zero.mp e

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem ex_maximal (P : Ideal A) [P.IsMaximal] :
    ∃ p : A →ₐ[K] K, atPoint p = P := by
  let _ := Ideal.Quotient.field P
  let _ := finite_of_finite_type_of_isJacobsonRing K (A ⧸ P)
  let φ : (A ⧸ P) →ₐ[K] K := IsAlgClosed.lift
  refine ⟨φ.comp (Ideal.Quotient.mkₐ K P), ?_⟩
  ext a
  rw [mem_atPoint]
  change φ (Ideal.Quotient.mk P a) = 0 ↔ a ∈ P
  have hφ : Function.Injective φ := φ.injective
  rw [← map_zero φ, hφ.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem ex_maximal_unique (P : Ideal A) [P.IsMaximal] :
    ∃! p : A →ₐ[K] K, atPoint p = P := by
  obtain ⟨p,hp⟩ := ex_maximal (K := K) P
  exact ⟨p,hp,fun _ hh => mark_ideal_injective (K := K) (hh.trans hp.symm)⟩

end
end BiranII
