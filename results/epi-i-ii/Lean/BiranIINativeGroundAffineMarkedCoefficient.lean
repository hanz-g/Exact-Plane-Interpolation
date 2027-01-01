import Mathlib.AlgebraicGeometry.AffineScheme
/-! A genuine field-valued mark in the original affine chart. The
coefficient is the unique actual Spec-map coefficient and its ground
compatibility follows from the simultaneous physical projections. -/
namespace BiranII.NativeGroundAffineMarkedCoefficient
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_ground_affine_point_algHom
    {k K A : Type u} [Field k] [Field K] [CommRing A] [Algebra k K] [Algebra k A]
    (u : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A))
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    ∃ φ : A →ₐ[k] K, Spec.map (CommRingCat.ofHom φ.toRingHom) = u := by
  obtain ⟨f,hf⟩ := Spec.map_surjective u
  have hcomp : CommRingCat.ofHom (algebraMap k A) ≫ f =
      CommRingCat.ofHom (algebraMap k K) := by
    apply Spec.map_injective
    calc
      _ = Spec.map f ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) := Spec.map_comp _ _
      _ = u ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) :=
        congrArg (fun w => w ≫ Spec.map (CommRingCat.ofHom (algebraMap k A))) hf
      _ = _ := hu
  let φ : A →ₐ[k] K := {
    toRingHom := f.hom
    commutes' := fun z => congrArg
      (fun (h : CommRingCat.of k ⟶ CommRingCat.of K) => h.hom z) hcomp }
  have he : CommRingCat.ofHom φ.toRingHom = f := by
    ext z
    rfl
  exact ⟨φ,(congrArg Spec.map he).trans hf⟩

/-- On the very same selected field fibre, a marked section with its
actual original affine factor and the two original projections produces
a k-algebra-valued point of that chart. -/
theorem actual_native_ground_affine_mark_factor
    {k K A : Type u} [Field k] [Field K] [CommRing A] [Algebra k K] [Algebra k A]
    {Y T : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k))
    (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (r : T ⟶ Spec (CommRingCat.of K)) (j : T ⟶ Y)
    (hBase : j ≫ π = r ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (m : Spec (CommRingCat.of K) ⟶ T) (hm : m ≫ r = 𝟙 _)
    (u : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A))
    (hU : m ≫ j = u ≫ v) :
    ∃ φ : A →ₐ[k] K, m ≫ j = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ v := by
  have hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    calc
      _ = u ≫ (v ≫ π) := congrArg (u ≫ ·) hv.symm
      _ = (u ≫ v) ≫ π := (Category.assoc _ _ _).symm
      _ = (m ≫ j) ≫ π := congrArg (· ≫ π) hU.symm
      _ = m ≫ (j ≫ π) := Category.assoc _ _ _
      _ = m ≫ (r ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
        congrArg (m ≫ ·) hBase
      _ = (m ≫ r) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) :=
        (Category.assoc _ _ _).symm
      _ = _ := by rw [hm,Category.id_comp]
  obtain ⟨φ,hφ⟩ := actual_native_ground_affine_point_algHom u hu
  exact ⟨φ,hU.trans (congrArg (· ≫ v) hφ.symm)⟩

end
end BiranII.NativeGroundAffineMarkedCoefficient
