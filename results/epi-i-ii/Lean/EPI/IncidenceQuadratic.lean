import EPI.IncidenceComplete
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Changing coefficients and completing the quadratic algebra R[t]/(t²−2). All divisibility tests reduce to the two coordinates. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

variable {R S : Type*} [CommRing R] [CommRing S] {p : R} {f : R →+* S}

abbrev Quad (R : Type*) [CommRing R] := QuadraticAlgebra R 2 0

def change (f : R →+* S) : Quad R →+* Quad S where
  toFun z := ⟨f z.re,f z.im⟩
  map_zero' := by ext <;> simp
  map_one' := QuadraticAlgebra.ext (map_one f) (map_zero f)
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [map_ofNat]

@[simp] theorem re_change (f : R →+* S) (z : Quad R) : (change f z).re = f z.re := rfl

@[simp] theorem im_change (f : R →+* S) (z : Quad R) : (change f z).im = f z.im := rfl

theorem change_star (f : R →+* S) (z : Quad R) :
    change f (star z) = star (change f z) := by
  ext <;> simp

theorem coords (p : R) (z : Quad R) :
    algebraMap R (Quad R) p ∣ z ↔ p ∣ z.re ∧ p ∣ z.im := by
  constructor
  · rintro ⟨v,rfl⟩
    rw [← Algebra.smul_def]
    exact ⟨⟨v.re,rfl⟩,⟨v.im,rfl⟩⟩
  rintro ⟨⟨a,u⟩,⟨b,v⟩⟩
  refine ⟨⟨a,b⟩,?_⟩
  rw [← Algebra.smul_def]
  exact QuadraticAlgebra.ext u v

theorem Modulus.quad (m : Modulus p f) :
    Modulus (algebraMap R (Quad R) p) (change f) := by
  intro z
  rw [coords,← m,← m]
  exact ⟨fun e => ⟨congrArg QuadraticAlgebra.re e,congrArg QuadraticAlgebra.im e⟩,
    fun e => QuadraticAlgebra.ext e.1 e.2⟩

theorem Complete.quad (m : Complete p) :
    Complete (algebraMap R (Quad R) p) := by
  constructor
  · intro z h
    simp only [← map_pow,coords] at h
    exact QuadraticAlgebra.ext (m.sep _ fun n => (h n).1) (m.sep _ fun n => (h n).2)
  intro u h
  simp only [← map_pow,coords,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub] at h ⊢
  obtain ⟨x,hx⟩ := m.lift (fun i => (u i).re) (fun i => (h i).1)
  obtain ⟨y,hy⟩ := m.lift (fun i => (u i).im) (fun i => (h i).2)
  exact ⟨⟨x,y⟩,fun i => ⟨hx i,hy i⟩⟩

end
end EPI.Incidence
