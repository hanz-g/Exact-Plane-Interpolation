import Mathlib.AlgebraicGeometry.Scheme

/-! Global coefficient maps of genuine schemes commute with precomposition
of the coefficient ring, by Γ(Spec R) naturality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPI.ActualSpecGlobalScalar
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {Y : Scheme.{u}}

abbrev coefficient (p : Y ⟶ Spec (CommRingCat.of S)) : S →+* Γ(Y,⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ p.appTop).hom

theorem coefficient_comp (p : Y ⟶ Spec (CommRingCat.of S)) (c : R →+* S) :
    (coefficient p).comp c =
      coefficient (p ≫ Spec.map (CommRingCat.ofHom c)) := by
  apply RingHom.ext
  intro a
  have h :
      CommRingCat.ofHom c ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ p.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (p ≫ Spec.map (CommRingCat.ofHom c)).appTop :=
    Scheme.ΓSpecIso_inv_naturality_assoc (CommRingCat.ofHom c) p.appTop
  exact ConcreteCategory.congr_hom h a

end EPI.ActualSpecGlobalScalar
