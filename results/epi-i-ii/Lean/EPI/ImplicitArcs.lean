import EPI.ImplicitIncidence

/-! Every allowed first-order velocity on the unpaired chart integrates to an actual power-series arc of the line and node equations. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
variable {n : ℕ} {u v : ι → K}

variable {F : κ → Expression ι}

open PowerSeries
variable {x y : ι → PowerSeries K} {w : κ → PowerSeries K}

variable {r : ℕ}


open EPI.Incidence.Coble.Normal Matrix

def pathValue (u : ι → K) (i : ι) : PowerSeries K := X * C (u i)

theorem path_zero (u : ι → K) : constantCoeff ∘ pathValue u = 0 := by
  funext i
  simp [pathValue]

theorem path_first (u : ι → K) : twoDigits K ∘ pathValue u = eps ∘ u := by
  funext i
  change jet (constantCoeff (X*C (u i))) (coeff (0+1) (X*C (u i))) = eps (u i)
  simp [eps]

theorem integrate [Fintype ι] [DecidableEq ι] {F : Equations ι}
    (b : value F u = 0) (t : IsUnit (slope F u u).det) (v : ι → K) :
    ∃ y : ι → PowerSeries K, value F y = pathValue (slope F u u *ᵥ v) ∧
      constantCoeff ∘ y = u ∧ twoDigits K ∘ y = vary u v := by
  obtain ⟨y,l,h⟩ := prescribed_values b t (path_zero (slope F u u *ᵥ v))
  let d := fun i => coeff 1 (y i)
  have z : twoDigits K ∘ y = vary u d := by
    funext i
    change jet (constantCoeff (y i)) _ = jet (u i) _
    rw [show constantCoeff (y i) = u i from congrFun h i]
  have q := value_map (twoDigits K) F y
  rw [l,path_first,z,linearize,b] at q
  have s : slope F u u *ᵥ v = slope F u u *ᵥ d := funext fun i => scalar_eps.mp (congrFun q i)
  have a := Matrix.mulVec_injective_of_isUnit ((slope F u u).isUnit_iff_isUnit_det.mpr t) s
  exact ⟨y,l,h,by rw [a,z]⟩

open Marked

theorem realize_unpaired (e : FieldOfDefinition →+* K) {d : Point K}
    (h : Unpaired (vary (point e) d)) :
    ∃ y : Point (PowerSeries K), Unpaired y ∧ constantCoeff ∘ y = point e ∧
      twoDigits K ∘ y = vary (point e) d := by
  obtain ⟨y,l,r,t⟩ := integrate (point_solves e) (point_unit e) d
  refine ⟨y,fun i => ?_,r,t⟩
  have q := h i
  rw [linearize,point_solves] at q
  have u := congrArg TrivSqZeroExt.snd q
  change (slope system (point e) (point e) *ᵥ d) (i.castAdd 11) = 0 at u
  rw [l,pathValue,u,map_zero,mul_zero]

end
end EPI.Incidence.Implicit
