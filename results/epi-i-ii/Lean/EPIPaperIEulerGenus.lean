import EPIPaperIEulerPresentation

/-! Genus of a pointed integral curve read directly from the propagated Euler value. -/
namespace EPI.Incidence.Coble.CurveEuler
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
open EPI.Incidence.Coble.TwoBranches
open Scheme.Modules

open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.Thickness (baseMap SmoothingData)
open EPI.Incidence.Coble.Normal
variable {D B E C T : X.IdealSheafData}
variable {p : X ⟶ SpecOf (PowerSeries K)}

def HasGenus (k : Z ⟶ SpecOf K) (b : ℕ) : Prop :=
  let : Z.Over (Spec (.of K)) := ⟨k⟩
  ∃ h : FiniteDimensional K (Cohomology (O Z) 1), Z.genus K (_fd:=h) = b

theorem On.genus [IsIntegral Z] {k : Z ⟶ SpecOf K} [IsProper k] {b : ℕ}
    (v : On k (1 - (b : ℤ))) {s : SpecOf K ⟶ Z} (h : s ≫ k = 𝟙 _) : HasGenus k b := by
  let : Z.Over (Spec (.of K)) := ⟨k⟩
  have : IsProper (Z ↘ Spec (.of K)) := inferInstanceAs (IsProper k)
  have a : Value K (O Z) 2 (1 - (b : ℤ)) := v
  have := a.finite 1
  have z := eulerCharBelow_trivial_eq_one_sub_genus K (X:=Z) (s:=s) h
  have t := sub_right_inj.mp (z.symm.trans a.euler)
  exact ⟨a.finite 1,Int.ofNat_inj.mp t⟩

theorem common_point {I J : X.IdealSheafData} {q : X ⟶ SpecOf K}
    {s : SpecOf K ⟶ X} (e : I ⊔ J = s.ker) (h : s ≫ q = 𝟙 _) :
    ∃ f : SpecOf K ⟶ I.subscheme, f ≫ I.subschemeι ≫ q = 𝟙 _ := by
  have u : I.subschemeι.ker ≤ s.ker := by rw [ker_subschemeι,← e]; exact le_sup_left
  exact ⟨IsClosedImmersion.lift _ s u,by rw [← Category.assoc,IsClosedImmersion.lift_fac,h]⟩

end
end EPI.Incidence.Coble.CurveEuler
