import EPI.BridgeObstruction

/-! The slow restriction and simultaneous dimensions on the seam. All changes of the old slow equation already lie in the pencil. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}
variable {x : Point K} {e : FieldOfDefinition →+* K} {a b : K}

variable {l : EPI.Incidence.value Marked.system x = 0} {o : Marked.Open x}

open Module

variable {i : Label}

def endpoint (K : Type*) [Field K] : forms K 2 2 →ₗ[K] K where
  toFun q := atPair 0 1 q.val - 2 * atPair 1 0 q.val
  map_add' p q := by simp;ring
  map_smul' a p := by simp [smul_eq_C_mul];ring

theorem endpoint_kernel (q : forms K 2 2) : endpoint K q = 0 ↔
    ∃ a b, q.val = quadratic a b :=
  sub_eq_zero.trans (pencil_iff q.property)

def back (K : Type*) [Field K] : Bin K := X 1^2
theorem back_hom (K : Type*) [Field K] : (back K).IsHomogeneous 2 := isHomogeneous_X_pow _ _

theorem endpoint_back (K : Type*) [Field K] : endpoint K ⟨back K,back_hom K⟩ = 1 := by
  simp [endpoint,back]

theorem endpoint_onto (K : Type*) [Field K] : Function.Surjective (endpoint K) := by
  intro a
  exact ⟨a • ⟨back K,back_hom K⟩,by rw [map_smul,endpoint_back,smul_eq_mul,mul_one]⟩

def boundary (x : Point K) :
    (forms K 2 22 × forms K 2 2) →ₗ[K] Fast x × K :=
  (obstruction x).prodMap (endpoint K)

theorem both (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0) :
    Function.Surjective (boundary x) ∧ finrank K (Fast x) = 10 ∧
      finrank K (Fast x × K) = 11 ∧ finrank K (LinearMap.ker (boundary x)) = 15 := by
  let := EPI.Leading.forms_finite K 22
  let := EPI.Leading.forms_finite K 2
  have a : Function.Surjective (boundary x) := by
    rintro ⟨u,v⟩
    obtain ⟨p,rfl⟩ := onto o u
    obtain ⟨q,rfl⟩ := endpoint_onto K v
    exact ⟨(p,q),rfl⟩
  have b : finrank K (Fast x × K) = 11 := by rw [finrank_prod,fast_rank o l,finrank_self]
  have t := (boundary x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr a,finrank_top,b,finrank_prod,EPI.Leading.forms_rank,
    EPI.Leading.forms_rank] at t
  exact ⟨a,fast_rank o l,b,by omega⟩

end
end EPI.Incidence.Coble.Bridge
