import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.RingTheory.Support

/-! General, two actual ambient functors and a localization statement. No
specialized plane scheme or coefficient model is unfolded in this module. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPI.AffineTildeCokernelSupport

universe u

/-- The actual open restriction of an O-module cokernel. -/
def restrictCokernelIso {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    {M N : Y.Modules} (a : M ⟶ N) :
    (Scheme.Modules.restrictFunctor j).obj (cokernel a) ≅
      cokernel ((Scheme.Modules.restrictFunctor j).map a) := by
  let E := Scheme.Modules.restrictFunctor j
  have := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts E
  let _ : E.Additive := Functor.additive_of_preservesBinaryBiproducts E
  exact PreservesCokernel.iso E a

/-- On the genuine affine scheme, tilde transports the module cokernel
back to the original sheaf cokernel when both given counits are iso. -/
def tildeCokernelIso {R : CommRingCat.{u}} {M N : (Spec R).Modules} (a : M ⟶ N)
    (hM : IsIso M.fromTildeΓ) (hN : IsIso N.fromTildeΓ) :
    tilde (cokernel ((moduleSpecΓFunctor (R := R)).map a)) ≅ cokernel a := by
  let G := moduleSpecΓFunctor (R := R)
  let F := tilde.functor R
  let eM : F.obj (G.obj M) ≅ M := @asIso ((Spec R).Modules) _ _ _ M.fromTildeΓ hM
  let eN : F.obj (G.obj N) ≅ N := @asIso ((Spec R).Modules) _ _ _ N.fromTildeΓ hN
  have h : F.map (G.map a) ≫ eN.hom = eM.hom ≫ a :=
    (Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality a
  exact PreservesCokernel.iso F (G.map a) ≪≫
    cokernel.mapIso (F.map (G.map a)) a eM eN h

set_option backward.isDefEq.respectTransparency false in
/-- The underlying additive stalk is zero exactly off the module support,
with the localization at the point's true prime complement. -/
theorem tilde_additiveStalk_isZero_iff {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (p : PrimeSpectrum R) :
    IsZero ((tilde M).presheaf.stalk p) ↔ p ∉ Module.support R M := by
  rw [AddCommGrpCat.isZero_iff_subsingleton, Module.notMem_support_iff]
  let e : LocalizedModule p.asIdeal.primeCompl M ≃ₗ[R] ((tilde M).presheaf.stalk p) :=
    IsLocalizedModule.iso p.asIdeal.primeCompl (tilde.toStalk M p).hom
  constructor
  · intro h
    let _ : Subsingleton ((tilde M).presheaf.stalk p) := h
    exact e.subsingleton
  · intro h
    let _ : Subsingleton (LocalizedModule p.asIdeal.primeCompl M) := h
    exact e.symm.subsingleton

end EPI.AffineTildeCokernelSupport
