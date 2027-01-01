import EPI.FastSmoothReduction

/-! Divided pullbacks specialize with their moving centers. Integral representatives are needed for six- and sixty-seven-degree polynomials, but no residue field section is required. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {x₀ : Point K} {r₀ w₁ : Levels → R K} {y₀ : Fin 2 → K}
variable {A₀ B₀ C₀ D₀ k₀ k₁ : K} {q₀ Q₀ : Bin K}
variable {w₂ g₂ : Levels → R L} {g₁ : Levels → R K}
variable {old moved : Ten → L × L} {S : Fin 3 → L}
variable {i₀ : Fin 2} {p₁ : K × K} {w₀ v₀ : Fin 2 → K}
variable {t₁ : Deformation π}
variable {k₁₀ : Ten}
variable {j₀ : Levels}

theorem strict_link (b : At π (markCoordinate p) (markCoordinate p')) (l : Linked π q q')
    (m : ℕ) (i : Fin 2) :
    Linked π (strict p i m q) (strict p' i m q') := by
  obtain ⟨Q,rfl,rfl⟩ := l
  obtain ⟨x,h,k⟩ := b 0
  obtain ⟨y,u,v⟩ := b 1
  refine ⟨strict (x,y) i m Q,?_,?_⟩
  · rw [strict_map]
    have r : (π.special x,π.special y) = p := Prod.ext h u
    rw [r]
  rw [strict_map]
  have r : (π.generic x,π.generic y) = p' := Prod.ext k v
  rw [r]

theorem link_zero (π : Place A K L) :
    At π (markCoordinate ((0,0) : K × K)) (markCoordinate ((0,0) : L × L)) := by
  intro i
  fin_cases i <;> exact Related.zero _

theorem link_blow (b : At π (markCoordinate p) (markCoordinate p')) (l : Linked π q q')
    (i : Fin 2) : Linked π (blow p i q) (blow p' i q') := by
  have h := strict_link b l 0 i
  rwa [strict_zero,strict_zero] at h

theorem link_X (π : Place A K L) (i : Fin n) :
    Linked π (X i) (X i) := ⟨X i,map_X ..,map_X ..⟩

end
end EPI.Incidence.Coble.FastSmooth
