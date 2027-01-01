import EPI.SeamHypersurfaceScaling

/-! Equality of the local ideals tested on all affine schemes. The common base algebra structure is recovered from the projective morphism. -/
namespace EPI.Incidence.Coble.Hypersurface
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
variable {d : ℕ} {F : MvPolynomial (Fin (n+1)) R}
abbrev Aff (R : Type u) [CommRing R] (n : ℕ) := SpecOf (MvPolynomial (Fin n) R)

def localIdeal (F : MvPolynomial (Fin (n+1)) R) (i : Fin (n+1)) :
    (Aff R n).IdealSheafData := principal (equation F i)

theorem same_ground {φ ψ : MvPolynomial (Fin n) R →+* S}
    (h : Spec.map (CommRingCat.ofHom φ) ≫ inclusion R i =
      Spec.map (CommRingCat.ofHom ψ) ≫ inclusion R k) :
    φ.comp MvPolynomial.C = ψ.comp MvPolynomial.C := by
  have e := congrArg (fun a => a ≫ ground R n) h
  rw [Category.assoc,Category.assoc,inclusion_base,inclusion_base,Copies.projection,
    ← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp] at e
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

theorem affine_agree (t : F.IsHomogeneous d) {φ ψ : MvPolynomial (Fin n) R →+* S}
    (h : Spec.map (CommRingCat.ofHom φ) ≫ inclusion R i =
      Spec.map (CommRingCat.ofHom ψ) ≫ inclusion R k) :
    (localIdeal F i).comap (Spec.map (CommRingCat.ofHom φ)) =
      (localIdeal F k).comap (Spec.map (CommRingCat.ofHom ψ)) := by
  have e := same_ground h
  let := (φ.comp MvPolynomial.C).toAlgebra
  let f : MvPolynomial (Fin n) R →ₐ[R] S := { φ with commutes' := fun _ => rfl }
  let g : MvPolynomial (Fin n) R →ₐ[R] S :=
    { ψ with commutes' := fun x => DFunLike.congr_fun e.symm x }
  obtain ⟨c,z⟩ := scalar (i:=i) (k:=k) t f g h
  rw [localIdeal,localIdeal,pull,pull]
  exact same (c.isUnit.pow d) z

end
end EPI.Incidence.Coble.Hypersurface
