import EPI.SeamProductInterpolation

/-! The monic root algebra over a ring is the product of one copy of the base ring for each label, as a base algebra. -/
namespace EPI.Incidence.Coble.BridgeProduct
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.ProjectiveRows
open Polynomial Bridge
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K] {e : FieldOfDefinition →+* K}
variable {ι : Type*} [Fintype ι] {f : ι → A} {i j : ι} {σ : A →+* B}

theorem read_bijective (d : Distinct f) : Function.Bijective (read d) := by
  constructor
  · intro x y h
    apply sub_eq_zero.mp
    have g : read d (x-y) = 0 := by rw [map_sub,h,sub_self]
    obtain ⟨P,t⟩ := Ideal.Quotient.mk_surjective (x-y)
    rw [← t] at g ⊢
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((kernel d P).mp g)
  intro v
  obtain ⟨P,rfl⟩ := interpolate d v
  exact ⟨Ideal.Quotient.mk _ P,rfl⟩

def split (d : Distinct f) : RootAlgebra f ≃ₐ[A] (ι → A) :=
  AlgEquiv.ofBijective (read d) (read_bijective d)

theorem split_apply (d : Distinct f) (P : Polynomial A) (i : ι) :
    split d (Ideal.Quotient.mk _ P) i = P.eval (f i) := rfl

theorem split_x (d : Distinct f) :
    split d (Ideal.Quotient.mk _ X) = f := by
  funext i
  rw [split_apply,eval_X]

theorem split_const (d : Distinct f) (a : A) :
    split d (Ideal.Quotient.mk _ (C a)) = fun _ => a := by
  funext i
  rw [split_apply,eval_C]

omit [Fintype ι] in
theorem distinct_map (d : Distinct f) (σ : A →+* B) : Distinct (σ ∘ f) := by
  intro i j n
  simpa only [map_sub,Function.comp_apply] using (d i j n).map σ
end
end EPI.Incidence.Coble.BridgeProduct
