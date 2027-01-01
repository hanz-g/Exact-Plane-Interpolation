import EPI.MarkedMeetSection

/-! A codimension-one multiplication image is complemented by any section detected at the common point. -/
namespace EPI.Incidence.Coble.MarkedMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.FastSmooth
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module EPI.Leading
open EPI.Incidence.Coble.Torsion
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T]
variable {U V : Submodule K T} {g x r : T}
variable {a b c : Div} {v : Ten → K × K} {f j l m : R K} {z : Fin 2 → K}

theorem supplement [IsDomain T] [Module.Finite K U] [Module.Finite K V]
    (e : g ≠ 0) (h : ∀ y ∈ U, g*y ∈ V) (t : x ∈ V)
    (p : ∀ y ∈ U, ∀ c : K, g*y + c • x = 0 → c = 0)
    (d : finrank K V = finrank K U + 1) (q : r ∈ V) :
    ∃ y ∈ U, ∃ c : K, g*y + c • x = r := by
  let M : U →ₗ[K] V :=
    ((LinearMap.mulLeft K g).domRestrict _).codRestrict _ fun y => h _ y.property
  let D := M.coprod (LinearMap.toSpanSingleton K V ⟨x,t⟩)
  have i : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨y,c⟩ u
    have k : g*y.val + c • x = 0 := congrArg Subtype.val u
    have b := p _ y.property _ k
    rw [b,zero_smul,add_zero] at k
    exact Prod.ext (Subtype.ext ((mul_eq_zero.mp k).resolve_left e)) b
  have a : LinearMap.range D = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj i,finrank_prod,finrank_self,d]
  obtain ⟨⟨y,c⟩,k⟩ := LinearMap.range_eq_top.mp a ⟨r,q⟩
  exact ⟨y.val,y.property,c,congrArg Subtype.val k⟩

end
end EPI.Incidence.Coble.MarkedMeet
