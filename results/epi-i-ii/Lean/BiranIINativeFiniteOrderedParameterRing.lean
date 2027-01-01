import BiranIINativeAffineMarkParameterRing

/-! Fin n has universe zero while the exact native parameter ring uses a label type in the same
universe as k. The literal lifted Fin n roster is the same labels via ULift.up/down. All ring
and point operations here are those of the native coproduct, not a new model. -/
namespace BiranII.NativeFiniteOrderedParameterRing
open CategoryTheory CategoryTheory.Limits
open BiranII.NativeAffineMarkParameterRing
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [CommRing k] {n : ℕ}

abbrev orderedParameterFamily (A : Fin n → CommAlgCat.{u} k) :
    ULift.{u} (Fin n) → CommAlgCat.{u} k :=
  fun i => A i.down

abbrev orderedParameterRing (A : Fin n → CommAlgCat.{u} k) : CommAlgCat.{u} k :=
  parameterRing (orderedParameterFamily A)

abbrev orderedParameterInclusion (A : Fin n → CommAlgCat.{u} k) (i : Fin n) :
    A i →ₐ[k] orderedParameterRing A :=
  parameterInclusion (orderedParameterFamily A) ⟨i⟩

abbrev orderedParameterPoint (A : Fin n → CommAlgCat.{u} k)
    {F : Type u} [CommRing F] [Algebra k F]
    (q : ∀ i, A i →ₐ[k] F) : orderedParameterRing A →ₐ[k] F :=
  parameterPoint (orderedParameterFamily A) (fun i => q i.down)

theorem orderedParameterPoint_inclusion (A : Fin n → CommAlgCat.{u} k)
    {F : Type u} [CommRing F] [Algebra k F]
    (q : ∀ i, A i →ₐ[k] F) (i : Fin n) (x : A i) :
    orderedParameterPoint A q (orderedParameterInclusion A i x) = q i x :=
  parameterPoint_inclusion (orderedParameterFamily A) (fun i => q i.down) ⟨i⟩ x

theorem orderedParameterPoint_unique (A : Fin n → CommAlgCat.{u} k)
    {F : Type u} [CommRing F] [Algebra k F]
    (q : ∀ i, A i →ₐ[k] F) (Q : orderedParameterRing A →ₐ[k] F)
    (hQ : ∀ i x, Q (orderedParameterInclusion A i x) = q i x) :
    Q = orderedParameterPoint A q :=
  parameterPoint_unique (orderedParameterFamily A) (fun i => q i.down) Q (by
    intro i x
    rcases i with ⟨i⟩
    exact hQ i x)
end
end BiranII.NativeFiniteOrderedParameterRing
