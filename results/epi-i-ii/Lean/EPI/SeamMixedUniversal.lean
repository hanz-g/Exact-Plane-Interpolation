import EPI.SeamMixedGraph

/-! The parameter and surface descriptions agree as maps to the ambient product after any base change. -/
namespace EPI.Incidence.Coble.MixedInverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet Image MvPolynomial
open EPI.Incidence.Coble.NormalBase
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {e : FieldOfDefinition →+* K} {x : Point K} {j : Ten} {n : Node}
variable {p : K × K} {F G : H 3 K} {d : ℕ} {Q : Quartics (point e)}
variable {u v w : Fin 2 → A} {P R : Fin 3 → A} {a b c : A} {i k : Fin 2}

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.PlaneBlowup
variable {r : Patch} {s : PatchIndex} {z w₀ v₀ : Fin 2 → K} {j₀ : Ten}
open EPI.Incidence.Coble.ParameterOpen
variable {U W : ParameterOpen.Window e F} {G₀ : Piece K}

variable [CharZero K] [IsAlgClosed K]

theorem universal (U : ParameterOpen.Window e F) (Q : Quartics (point e)) (i : Fin 2) :
    Agrees (pointOf e U.index (ParameterOpen.push (U.piece Q i)))
      (imageOf e (PlaneBlowup.ray i (ParameterOpen.value (U.piece Q i)))) := by
  apply ambient
  intro ψ
  obtain ⟨z,h⟩ := closed_eval ψ (ParameterOpen.push (U.piece Q i))
  obtain ⟨l,t,k⟩ := graph_point (U.piece Q i) ψ h
  rw [ray_map]
  refine ⟨z,h,ray_ne _ _,fun d => l (U.admissible z d),?_⟩
  apply (fractions _ _ (ray_ne _ _) _).mpr
  constructor
  · rw [← slope_value]
    exact t
  intro r
  rw [← slope_value,← slope_value]
  exact k r

theorem arbitrary (U : ParameterOpen.Window e F) (Q : Quartics (point e)) (i : Fin 2)
    (ψ : Param (U.piece Q i) →ₐ[K] A) :
    Agrees (pointOf e U.index (ψ.comp (ParameterOpen.push (U.piece Q i))))
      (imageOf e (PlaneBlowup.ray i (ψ (ParameterOpen.value (U.piece Q i))))) := by
  have t := (universal U Q i).map ψ.toRingHom
  rw [image_map,ray_map,point_map] at t
  exact t

theorem on_surface (U : ParameterOpen.Window e F) (Q : Quartics (point e)) (i : Fin 2)
    (ψ : Surface (U.piece Q i) →ₐ[K] A) :
    Agrees (pointOf e U.index (ψ.comp (ParameterOpen.project (U.piece Q i))))
      (imageOf e (PlaneBlowup.ray i (ψ (ParameterOpen.coordinate (U.piece Q i))))) := by
  obtain ⟨d⟩ := U.iso Q i
  have t := arbitrary U Q i (ψ.comp d.iso.symm.toAlgHom)
  have w : (ψ.comp d.iso.symm.toAlgHom).comp (ParameterOpen.push (U.piece Q i)) =
      ψ.comp (ParameterOpen.project (U.piece Q i)) :=
    AlgHom.ext fun p => congrArg ψ (d.readback.2 p)
  rw [w,show (ψ.comp d.iso.symm.toAlgHom) (ParameterOpen.value (U.piece Q i)) =
      ψ (ParameterOpen.coordinate (U.piece Q i)) from congrArg ψ d.readback.1] at t
  exact t
end
end EPI.Incidence.Coble.MixedInverse
