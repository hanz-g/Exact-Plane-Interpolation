import EPI.SeamKernelProjection

/-! Every multiple from a preceding layer occurs. Truncating the required jet quotient gives all auxiliary coordinates. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}

variable {w r g₀ g₁ : Levels → R K}

variable {w' r' : Levels → R K} {z z' : Fin 11 → K}

open EPIShared.ActualAtSitesMatrix
variable {ι : Type*} {l : ι → ℕ}

variable {ξ η : Aux K}

variable {y : Fixed v}

theorem inflate_short (t : ∀ i, Short (sizes i) (g₀ i)) :
    inflate trims (extract trims g₀) = g₀ := by
  funext i
  change unpack (pack (trims i) (g₀ i)) = g₀ i
  apply unpack_pack
  exact (t i).imp_right (by unfold trims;omega)

theorem restore_layer (a : j ∈ sections v J) (t : g ∈ sections v (layer n 0)) :
    j*g ∈ sections v (layer (n+1) 0) := by
  rw [← peel_sections v n (by decide : 0 ≤ 2)] at t
  have d : 0 ≤ (layer (n+1) 0 - J).1 := by rw [peel_degree];exact layer_nonneg ..
  simpa only [add_sub_cancel] using sections_mul (by decide : 0 ≤ J.1) d a t

def restore (a : j ∈ sections v J) (b : Layers v 0) : Layers v 1 :=
  fun i => ⟨_,restore_layer a (b i).property⟩

theorem translated_null (a : A) : translated (m:=m) a 0 = 0 := by
  simpa only [sub_self] using translated_sub (m:=m) a 0 0

theorem kernel_member (a : Nodal x j) (u : j ∈ sections (site x) J)
    (b : Layers (site x) 0) (f : R K) :
    ∃ ξ : Aux K, fixedMap (site x) j f (0,restore u b,ξ) = 0 := by
  let q : Fixed (site x) := (0,restore u b,0)
  have z : atNode x ∘ entries (site x) q = 0 := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [entries_zero,q]
    rw [Function.comp_apply,entries_succ]
    change atNode x (j * (b i).val) = 0
    rw [map_mul,a.vanishes,zero_mul]
  have c : Orders x f (entries (site x) q) := by
    intro i
    have l := translated_map (atNode x) f (entries (site x) q)
    rw [z,translated_null] at l
    have y := congrFun l i
    rw [Function.comp_apply,Pi.zero_apply] at y
    rw [y]
    exact Along.zero _
  obtain ⟨g,t,_⟩ := (jet_auxiliary a).mp c
  refine ⟨extract trims g,fixed_iff.mpr ?_⟩
  have l := inflate_short (g₀:=g) fun i => (t i).short
  change Jets j f (entries (site x) q) (inflate trims (extract trims g))
  rwa [l]

theorem projection_eq [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) (u : Aligned (point e) f) :
    LinearMap.range (projectionMap (site (point e)) (affine F) f) =
      LinearMap.range (timesMap (site (point e)) (affine F)) := by
  refine le_antisymm (projection_le e z u) ?_
  rintro _ ⟨b,rfl⟩
  have a := (affine_sextic e z).1.mem
  obtain ⟨ξ,k⟩ := kernel_member (node e z) a b f
  exact ⟨⟨_,LinearMap.mem_ker.mpr k⟩,rfl⟩

end
end EPI.Incidence.Coble.Seam
