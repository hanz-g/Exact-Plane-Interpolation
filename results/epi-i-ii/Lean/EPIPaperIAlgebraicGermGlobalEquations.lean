import EPIPaperIAlgebraicGermFiniteSurface

/-! The original equations vanish on the entire affine presentation, hence on its smooth neighborhood, before localization or completion. -/
namespace EPI.Incidence.Coble.AlgebraicGerm
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image hiding pull
open EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.ProjCoordinates (space inclusion coords dehom)
open EPI.Incidence.Coble.LineScheme (pull opposite)
open EPI.Incidence.Coble.FiberEquation (oldLine)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.MarkLine (Points)

variable {A B : Type u} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f} {V : Cover T s}
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K} {W : Ten → Fin 2 → PowerSeries K}
open EPI.Incidence.Coble.CenterMeet
attribute [local instance] RingHom.ker_isPrime

open EPI.Incidence.Coble.MarkedSmooth (Local)
open EPI.Incidence.Implicit
variable {β : Type} {x : Input → K} {G : β → Expression Input}
variable {ρ : RingAt G x →+* K} {σ : Local ρ →+* PowerSeries K}

theorem global_equations {ι κ : Type} {H : β → Expression ι} {z : ι → K}
    {F : κ → Expression ι} {a : κ → β} (p : ∀ i, H (a i) = F i)
    (b : run F 0 z = 0) (φ : RingAt H z →+* A) :
    let u := φ.comp (toRing H z)
    run F (u (baseVar K ι)) (u ∘ unknown K) = 0 := by
  let u := φ.comp (toRing H z)
  funext i
  have m : constraint H z (a i) ∈ relations H z := Ideal.subset_span ⟨_,rfl⟩
  have c : u (constraint H z (a i)) = 0 :=
    (congrArg φ (Ideal.Quotient.eq_zero_iff_mem.mpr m)).trans (map_zero φ)
  have l : atValue 0 z (F i) = 0 := congrFun b i
  rw [constraint,Implicit.run,Implicit.run,p,l,map_zero,sub_zero,Implicit.evaluate_map] at c
  exact c

end
end EPI.Incidence.Coble.AlgebraicGerm
