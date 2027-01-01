import EPI.SeamFixedMap

/-! Observing the eleven higher polynomials is injective on the kernel. Its range is contained in the image of the previous layers under sextic multiplication. -/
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

theorem fixed_iff : fixedMap v j f y = 0 ↔
    Jets j f (entries v y) (inflate trims y.2.2) := by
  change extract sizes (fixedRows j f (entries v y) (inflate trims y.2.2)) = 0 ↔ _
  rw [extract_zero]
  exact ⟨fun t i => ⟨short_inflate _ i,t i⟩,fun t i => (t i).remainder⟩

def projectionMap (v : Ten → K × K) (j f : R K) :
    LinearMap.ker (fixedMap v j f) →ₗ[K] (Fin 11 → R K) where
  toFun y i := (y.val.2.1 i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def timesMap (v : Ten → K × K) (j : R K) : Layers v 0 →ₗ[K] (Fin 11 → R K) where
  toFun a i := j * (a i).val
  map_add' a b := by funext i;exact mul_add _ _ _
  map_smul' a b := by funext i;exact mul_smul_comm _ _ _

theorem times_injective (v : Ten → K × K) (l : j ≠ 0) : Function.Injective (timesMap v j) :=
  fun _ _ t => funext fun i => Subtype.ext (mul_left_cancel₀ l (congrFun t i))

theorem projection_injective (a : Nodal x j) (u : Aligned x f) :
    Function.Injective (projectionMap (site x) j f) := by
  let M := projectionMap (site x) j f
  suffices ∀ y, M y = 0 → y = 0 by
    intro b c h
    apply sub_eq_zero.mp
    apply this
    rw [map_sub,sub_eq_zero]
    exact h
  intro y b
  have h := fixed_iff.mp (LinearMap.mem_ker.mp y.property)
  have z := (entries_free x y.val).simple_zero (h.simple a.order.1 u.order 0)
  have k : entries (site x) y.val = 0 := by
    funext i
    refine Fin.cases z (fun i => ?_) i
    rw [entries_succ]
    exact congrFun b i
  have l : entries (site x) y.val = entries (site x) 0 := by rw [k,map_zero]
  have c : y.val.1 = 0 := by
    rw [entries_zero] at z
    simpa using congrArg (eval ![(0:K),0]) z
  have p : y.val.2.1 = 0 := funext fun i => Subtype.ext (congrFun b i)
  have r : Jets j f (entries (site x) y.val) (inflate trims 0) := by
    rw [l];exact fixed_iff.mp (map_zero _)
  have t := ((jet_auxiliary a).mp (a.orders h)).unique h r
  have d : y.val.2.2 = 0 := by rw [← extract_inflate trims y.val.2.2,t,extract_inflate]
  exact Subtype.ext (Prod.ext c (Prod.ext p d))

theorem projection_le [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) (u : Aligned (point e) f) :
    LinearMap.range (projectionMap (site (point e)) (affine F) f) ≤
      LinearMap.range (timesMap (site (point e)) (affine F)) := by
  rintro _ ⟨y,rfl⟩
  have h := fixed_iff.mp (LinearMap.mem_ker.mp y.property)
  choose g t l using ((entries_free _ y.val).kernel e z u
    (g₀:=inflate trims y.val.2.2) (fun i => (h i).remainder)).2
  refine ⟨fun i => ⟨g i,t i⟩,funext fun i => ?_⟩
  have b := l i
  rw [entries_succ] at b
  exact b.symm

end
end EPI.Incidence.Coble.Seam
