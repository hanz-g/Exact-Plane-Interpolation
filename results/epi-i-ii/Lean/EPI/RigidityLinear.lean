import EPI.RigidityModel

/-! Linearity on the eleven unrestricted layers and the two free old-line coefficients. -/
namespace EPI.Incidence.Coble.Rigidity
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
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
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {z z' : Cols → K}

def inputs (K : Type*) [Field K] : (Cols → K) →ₗ[K] (Levels → R K) where
  toFun := stack
  map_add' a b := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [stack,add_mul,add_add_add_comm]
    simp only [stack,Fin.cases_succ]
    exact congrFun (inflate_add sizesW (fun i => a (.inr (.inl i))) (fun i => b (.inr (.inl i)))) i
  map_smul' c a := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [stack,smul_eq_C_mul,mul_assoc]
    simp only [stack,Fin.cases_succ]
    exact congrFun (inflate_smul sizesW c (fun i => a (.inr (.inl i)))) i

def auxiliaries (K : Type*) [Field K] : (Cols → K) →ₗ[K] (Levels → R K) where
  toFun := aux
  map_add' _ _ := inflate_add trims _ _
  map_smul' _ _ := inflate_smul trims _ _

def translatedStack (s : Data K) (h : K) : (Cols → K) →ₗ[K] (Levels → R K) where
  toFun z := (freeze s z).transported h
  map_add' a b := by
    change _ ∘ inputs K (a+b) = _ ∘ inputs K a + _ ∘ inputs K b
    funext i
    simp [freeze]
  map_smul' c a := by
    change _ ∘ inputs K (c • a) = c • (_ ∘ inputs K a)
    funext i
    simp only [map_smul,Function.comp_apply,Pi.smul_apply,smul_eq_C_mul,map_mul,atPoint_C]
    rfl

def relations (s : Data K) (h : K) : (Cols → K) →ₗ[K] (Levels → R K) where
  toFun z := (freeze s z).rows h
  map_add' a b := by
    funext i
    change translated (secant h s.velocity s.sextic) (translatedStack s h (a+b)) i + adjustment s.sextic (C h) (auxiliaries K (a+b)) i =
      (translated (secant h s.velocity s.sextic) (translatedStack s h a) i + adjustment s.sextic (C h) (auxiliaries K a) i) +
      (translated (secant h s.velocity s.sextic) (translatedStack s h b) i + adjustment s.sextic (C h) (auxiliaries K b) i)
    simp only [map_add,translated_add,adjustment,following,Pi.add_apply]
    split <;> simp only [mul_add,mul_zero] <;> abel
  map_smul' c a := by
    funext i
    change translated (secant h s.velocity s.sextic) (translatedStack s h (c • a)) i + adjustment s.sextic (C h) (auxiliaries K (c • a)) i =
      c • (translated (secant h s.velocity s.sextic) (translatedStack s h a) i + adjustment s.sextic (C h) (auxiliaries K a) i)
    simp only [map_smul,translated_smul,adjustment,following,Pi.smul_apply]
    split <;> simp [smul_add,smul_sub]

end
end EPI.Incidence.Coble.Rigidity
