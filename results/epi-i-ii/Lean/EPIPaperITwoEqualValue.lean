import EPIPaperITwoBranchStalk

/-! An elementary fibre product description with two arbitrary closed branches. -/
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

def patch (l : A →+* F) (r : B →+* F) : Subring (A × B) where
  carrier := {z | l z.1 = r z.2}
  mul_mem' := by
    intro x y hx hy
    exact (map_mul l x.1 y.1).trans
      ((congrArg₂ (· * ·) hx hy).trans (map_mul r x.2 y.2).symm)
  one_mem' := (map_one l).trans (map_one r).symm
  add_mem' := by
    intro x y hx hy
    exact (map_add l x.1 y.1).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add r x.2 y.2).symm)
  zero_mem' := (map_zero l).trans (map_zero r).symm
  neg_mem' := by
    intro x hx
    exact (map_neg l x.1).trans ((congrArg Neg.neg hx).trans (map_neg r x.2).symm)

theorem compatible (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hp : f.ker ⊔ g.ker = p.ker) {l : A →+* F} {r : B →+* F}
    (hl : l.comp f = p) (hr : r.comp g = p)
    (a : A) (b : B) (h : l a = r b) : ∃ z, f z = a ∧ g z = b := by
  obtain ⟨x,rfl⟩ := hf a
  obtain ⟨y,rfl⟩ := hg b
  have hx : x - y ∈ f.ker ⊔ g.ker := by
    rw [hp, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hl x).symm.trans (h.trans (DFunLike.congr_fun hr y))
  obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp hx
  refine ⟨x-u, ?_, ?_⟩
  · rw [map_sub,RingHom.mem_ker.mp hu,sub_zero]
  · rw [show x-u=y+v by linear_combination -huv,map_add,RingHom.mem_ker.mp hv,add_zero]

end
end EPI.Incidence.Coble.TwoBranches
