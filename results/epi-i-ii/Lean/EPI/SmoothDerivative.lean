import EPI.SmoothRows

/-! Read the derivative on an actual arc of inputs by naturality of the universal integer equations. The external smoothing parameter is kept zero during this calculation. -/
namespace EPI.Incidence.Coble.Smoothing
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}

variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}


variable {b c : Data A} {s : Data K} {t : Data L}


open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {z : Input → K} {dx : Motion K}

def jacobian (s : Data K) := Implicit.differential equations (encode s)

def horizontal (s : Data K) : (Input → K) →ₗ[K] (Old → K) :=
  (LinearMap.funLeft K K Sum.inl).comp (jacobian s)

def vertical (s : Data K) : (Input → K) →ₗ[K] Outputs K :=
  (LinearMap.funLeft K K Sum.inr).comp (jacobian s)

theorem split_surjective (s : Data K) (l : Function.Surjective (horizontal s))
    (r : ∀ y : Outputs K, ∃ z, horizontal s z = 0 ∧ vertical s z = y) :
    Function.Surjective (jacobian s) := by
  intro b
  obtain ⟨u,q⟩ := l (b ∘ Sum.inl)
  obtain ⟨w,h,t⟩ := r (b ∘ Sum.inr - vertical s u)
  refine ⟨u+w,?_⟩
  have a : horizontal s (u+w) = b ∘ Sum.inl := by rw [map_add,q,h,add_zero]
  have c : vertical s (u+w) = b ∘ Sum.inr := by rw [map_add,t,add_sub_cancel]
  funext i
  cases i with
  | inl i => exact congrFun a i
  | inr i => exact congrFun c i

theorem lead_unique {a b c : K} {u : L} (h : Lead arc a b u) (l : Lead arc a c u) :
    b = c := by
  obtain ⟨p,v,r⟩ := h
  obtain ⟨q,w,s⟩ := l
  have k := π.inj (r.trans s.symm)
  rw [k,w] at v
  exact congrArg TrivSqZeroExt.snd v.symm

theorem differentiate (arc : Arc π) (h : Bounded s) (k : Bounded t)
    (l : ∀ i, Related π (encode s i) (encode t i)) :
    ∃ z, ∀ i, Lead arc (s.total 0 i) (jacobian s z i) (t.total 0 i) := by
  choose y a b using l
  let z : Input → K := fun i => (arc.first (y i)).snd
  have q : arc.first ∘ y = vary (encode s) z := by
    funext i
    exact TrivSqZeroExt.ext ((arc.value (y i)).trans (a i)) rfl
  have d := Implicit.run_map arc.first equations 0 y
  rw [map_zero,q,Implicit.formula,h.evaluate] at d
  have v := Implicit.run_map π.generic equations 0 y
  rw [map_zero,show π.generic ∘ y = encode t from funext b,k.evaluate] at v
  exact ⟨z,fun i => ⟨Implicit.run equations 0 y i,congrFun d i,congrFun v i⟩⟩

end
end EPI.Incidence.Coble.Smoothing
