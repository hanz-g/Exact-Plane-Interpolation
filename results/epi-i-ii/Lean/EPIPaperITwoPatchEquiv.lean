import EPIPaperITwoEqualValue

/-! The local ring on the scheme-theoretic union, with no hypothesis of comaximality. -/
namespace EPI.Incidence.Coble.TwoBranches
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {R A B F : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing F]
variable {f : R →+* A} {g : R →+* B} {p : R →+* F}

theorem patch_equiv (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hp : f.ker ⊔ g.ker = p.ker) (sp : Function.Surjective p) :
    ∃ (l : A →+* F) (r : B →+* F),
      Function.Surjective l ∧ Function.Surjective r ∧
      l.comp f = p ∧ r.comp g = p ∧
      Nonempty ((R ⧸ (f.ker ⊓ g.ker)) ≃+* ↥(patch l r)) := by
  let l := f.liftOfSurjective hf ⟨p,le_sup_left.trans hp.le⟩
  let r := g.liftOfSurjective hg ⟨p,le_sup_right.trans hp.le⟩
  have hl : l.comp f = p := RingHom.liftOfSurjective_comp _ _ _
  have hr : r.comp g = p := RingHom.liftOfSurjective_comp _ _ _
  refine ⟨l,r,?_,?_,hl,hr,?_⟩
  · intro b
    obtain ⟨x,rfl⟩ := sp b
    exact ⟨f x,DFunLike.congr_fun hl x⟩
  · intro b
    obtain ⟨x,rfl⟩ := sp b
    exact ⟨g x,DFunLike.congr_fun hr x⟩
  let m : R →+* ↥(patch l r) := (f.prod g).codRestrict (patch l r) fun x =>
    (DFunLike.congr_fun hl x).trans (DFunLike.congr_fun hr x).symm
  have hm : Function.Surjective m := by
    rintro ⟨⟨a,b⟩,h⟩
    obtain ⟨x,u,v⟩ := compatible hf hg hp hl hr a b h
    exact ⟨x,Subtype.ext (Prod.ext u v)⟩
  have hk : f.ker ⊓ g.ker = m.ker := by
    ext x
    change f x = 0 ∧ g x = 0 ↔ m x = 0
    rw [Subtype.ext_iff, Prod.ext_iff]
    rfl
  exact ⟨(Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective hm)⟩

end
end EPI.Incidence.Coble.TwoBranches
