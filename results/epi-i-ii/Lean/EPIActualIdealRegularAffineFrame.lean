import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.Basic

/-! A rank-one affine frame of the actual ideal sheaf, with the multiplier
read back through its canonical inclusion. Only existing ideal-sheaf and
flatness primitives are used; the effective Cartier and monoidal libraries
are not imported. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualIdealRegularFrame
universe u
noncomputable section
variable {X : Scheme.{u}} (I : X.IdealSheafData)

def generatorSection (U : X.affineOpens) (a : Γ(X,U.val))
    (hIa : I.ideal U = Ideal.span (Set.singleton a)) : Γ(I.sheaf,U.val) :=
  I.sectionMk a (by
    rw [I.sections_eq_ideal U,hIa]
    exact Ideal.subset_span (Set.mem_singleton a))

private theorem regular_restrict_affine {U V : X.affineOpens} (hVU : V.val ≤ U.val)
    {a : Γ(X,U.val)} (ha : IsSMulRegular Γ(X,U.val) a) :
    IsSMulRegular Γ(X,V.val) (X.presheaf.map (homOfLE hVU).op a) := by
  let f := 𝟙 X
  have e : V.val ≤ f ⁻¹ᵁ U.val := hVU
  let q := f.appLE U.val V.val e
  let _ := q.hom.toAlgebra
  have : Module.Flat Γ(X,U.val) Γ(X,V.val) := f.flat_appLE U.property V.property e
  have hq : q a = X.presheaf.map (homOfLE hVU).op a := rfl
  rw [← hq]
  simpa only [RingHom.algebraMap_toAlgebra] using ha.of_flat (S := Γ(X,V.val))

/-- Over a smaller affine open, multiplying by the restricted actual local
generator bijects the structure-ring sections with the sections of this ideal sheaf. -/
theorem scalar_mul_generator_bijective_on_affine (U V : X.affineOpens) (hVU : V.val ≤ U.val)
    (a : Γ(X,U.val)) (ha : IsSMulRegular Γ(X,U.val) a)
    (hIa : I.ideal U = Ideal.span (Set.singleton a)) :
    Function.Bijective fun r : Γ(X,V.val) ↦
      r • I.sheaf.presheaf.map (homOfLE hVU).op (generatorSection I U a hIa) := by
  let q := X.presheaf.map (homOfLE hVU).op
  let c : Γ(X,V.val) := q a
  let s : Γ(I.sheaf,V.val) :=
    I.sheaf.presheaf.map (homOfLE hVU).op (generatorSection I U a hIa)
  let read (z : Γ(I.sheaf,V.val)) : Γ(X,V.val) :=
    Scheme.Modules.Hom.app (X := X) I.sheafι V.val z
  have hc : IsSMulRegular Γ(X,V.val) c := regular_restrict_affine hVU ha
  have hs : read s = c := by
    change Scheme.Modules.Hom.app (X := X) I.sheafι V.val
      (I.sheaf.presheaf.map (homOfLE hVU).op (generatorSection I U a hIa)) = q a
    rw [I.sheafι_app_map, generatorSection, I.sheafι_app_sectionMk]
  have hm (r : Γ(X,V.val)) : read (r • s) = c * r := by
    have h₁ : read (r • s) = r * read s := Scheme.Modules.Hom.app_smul I.sheafι r s
    have h₂ : r * read s = r * c := congrArg (r * ·) hs
    exact h₁.trans (h₂.trans (mul_comm r c))
  have hspan : I.ideal V = Ideal.span (Set.singleton c) := by
    calc
      _ = (I.ideal U).map q.hom := (I.map_ideal hVU).symm
      _ = (Ideal.span (Set.singleton a)).map q.hom :=
        congrArg (Ideal.map q.hom) hIa
      _ = _ := by
        rw [Ideal.map_span]
        exact congrArg _ (Set.image_singleton (f := q.hom) (a := a))
  change Function.Bijective (fun r : Γ(X,V.val) => r • s)
  constructor
  · intro r₁ r₂ h
    apply hc
    exact (hm r₁).symm.trans ((congrArg read h).trans (hm r₂))
  · intro t
    have ht : read t ∈ I.ideal V :=
      (congrArg (fun N : Ideal Γ(X,V.val) => read t ∈ N) (I.sections_eq_ideal V)).mp
        (I.sheafι_app_mem V.val t)
    rw [hspan] at ht
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp ht
    refine ⟨r,I.sheafι_app_injective V.val ?_⟩
    exact (hm r).trans ((mul_comm c r).trans hr)

end
end EPI.ActualIdealRegularFrame
