import EPIFlatFibre
import Mathlib.Algebra.DualNumber

/-! Actual first infinitesimal base and the fibre over its reduction.
No choice of a local splitting of the family is made. -/
namespace EPI.ExtRow.Thickening
open AlgebraicGeometry CategoryTheory TrivSqZeroExt
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [CommRing k]

abbrev reduction : CommRingCat.of (DualNumber k) ⟶ CommRingCat.of k :=
  CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom

theorem surj : Function.Surjective (reduction k).hom :=
  fun x => ⟨inl x,rfl⟩

instance closed_reduction : IsClosedImmersion (Spec.map (reduction k)) :=
  IsClosedImmersion.spec_of_surjective _ (surj k)

theorem eps_range (x : DualNumber k) :
    x.fst = 0 ↔ ∃ y : DualNumber k, DualNumber.eps * y = x := by
  constructor
  · intro h
    refine ⟨inl x.snd,TrivSqZeroExt.ext ?_ ?_⟩
    · rw [TrivSqZeroExt.fst_mul,DualNumber.fst_eps,zero_mul,h]
    · rw [DualNumber.snd_mul,DualNumber.fst_eps,DualNumber.snd_eps,zero_mul,zero_add,
        one_mul,TrivSqZeroExt.fst_inl]
  · rintro ⟨y,rfl⟩
    rw [TrivSqZeroExt.fst_mul,DualNumber.fst_eps,zero_mul]

theorem eps_kernel : RingHom.ker (reduction k).hom =
    Ideal.span ({DualNumber.eps} : Set (DualNumber k)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy⟩ := (eps_range k x).mp hx
    exact Ideal.mem_span_singleton.mpr ⟨y,hy.symm⟩
  · apply Ideal.span_le.mpr
    rintro x (rfl : x = (DualNumber.eps : DualNumber k))
    exact RingHom.mem_ker.mpr rfl

theorem eps_exact : Function.Exact ((DualNumber.eps : DualNumber k) * ·)
    ((DualNumber.eps : DualNumber k) * ·) := by
  intro x
  refine Iff.trans ?_ (eps_range k x)
  constructor
  · intro h
    have z := congrArg (TrivSqZeroExt.snd (R := k) (M := k)) h
    simpa only [DualNumber.snd_mul,DualNumber.fst_eps,DualNumber.snd_eps,
      zero_mul,zero_add,one_mul,TrivSqZeroExt.snd_zero] using z
  · intro h
    obtain ⟨y,rfl⟩ := (eps_range k x).mp h
    change (DualNumber.eps : DualNumber k) * (DualNumber.eps * y) = 0
    rw [← mul_assoc,DualNumber.eps_mul_eps,zero_mul]

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (DualNumber k)))

abbrev special := closedFibre f (reduction k)
abbrev parameterOn := baseScalar f DualNumber.eps

theorem dual_fibre [Flat f] :
    ∃ T : Thickening (parameterOn k f) (central (special k f)), T.p = quotient (special k f) :=
  flat_fibre f (reduction k) DualNumber.eps (surj k) (eps_kernel k) (eps_exact k)

end
end EPI.ExtRow.Thickening
