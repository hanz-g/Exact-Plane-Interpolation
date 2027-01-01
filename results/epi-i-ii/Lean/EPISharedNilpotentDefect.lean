import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A dimension estimate for two compatible tests. The ambient
module X may be infinite. Only the image of the obstruction map L
must be finite-dimensional. Even nilpotence is unnecessary. -/
namespace EPIShared
noncomputable section
set_option autoImplicit false
open LinearMap Module

variable {K X Y Z : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

theorem obstruction_rank (L : X →ₗ[K] Y) [FiniteDimensional K (range L)]
    (T : X →ₗ[K] X) (R : X →ₗ[K] Z) (P : Submodule K Y) [FiniteDimensional K P]
    (stable : ∀ x, L x = 0 → L (T x) = 0)
    (lift : ∀ x, L x = 0 → R x = 0)
    (central : ∀ x, R (T x) = 0)
    (previous : ∀ x, L (T x) = 0 → L x ∈ P) :
    finrank K (range R) ≤ finrank K P := by
  let I := L.rangeRestrict
  have onto : Function.Surjective I := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have st : ker I ≤ ker (I.comp T) := by
    intro x h
    apply mem_ker.mpr
    exact Subtype.ext (stable x (congrArg Subtype.val (mem_ker.mp h)))
  have li : ker I ≤ ker R := by
    intro x h
    exact mem_ker.mpr (lift x (congrArg Subtype.val (mem_ker.mp h)))
  let S := I.liftOfSurjective onto ⟨I.comp T,st⟩
  let G := I.liftOfSurjective onto ⟨R,li⟩
  have s (x) : S (I x) = I (T x) := equivOfSurjective_apply onto st
  have l (x) : G (I x) = R x := equivOfSurjective_apply onto li
  have e : range R = range G := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨I x,l x⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := onto y
      exact ⟨x,(l x).symm⟩
  have k : range S ≤ ker G := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := onto y
    rw [mem_ker,s,l,central]
  have d : ker S ≤ P.comap (range L).subtype := by
    intro y h
    obtain ⟨x,rfl⟩ := onto y
    rw [mem_ker,s] at h
    exact previous x (congrArg Subtype.val h)
  have j := Submodule.finrank_mono k
  have v : finrank K (ker S) ≤ finrank K P := by
    let f : ker S →ₗ[K] P := ((range L).subtype.comp (ker S).subtype).codRestrict _
      (fun y => d y.property)
    have h : Function.Injective f := fun _ _ m =>
      Subtype.ext ((range L).subtype_injective (congrArg (fun y : P => (y : Y)) m))
    exact finrank_le_finrank_of_injective h
  rw [e]
  have := G.finrank_range_add_finrank_ker
  have := S.finrank_range_add_finrank_ker
  omega

end
end EPIShared
