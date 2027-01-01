import EPI.MarkedSliceEncode

/-! Use the extended incidence map with nonzero prescribed right hand sides. Only the chosen obstruction columns and the one parameter vary. -/
namespace EPI.Incidence.Coble.MarkedSlice
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Germ
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {ρ : A →+* K} {al : K →+* A} {H : Germ.Chart} {k : Ten × Fin 2}
variable {W W' : Variables → A} {Z : Variables → K} {τ : Fin 4 ↪ Ten}
variable {b b' : Ten → A × A} {S : Columns K} {u₀ u₁ : Axes A}

def demand (v : Ten → K × K) (f p : R K) (H : Germ.Chart) (k : Ten × Fin 2)
    (S : Columns K) (al : K →+* A) (y : Axes A) (j : Option Conditions) :=
  j.elim (al (position v k) + y.along)
    (Sum.elim ((S.left.map al) *ᵥ y.fast) (Sum.elim ((S.right.map al) *ᵥ y.slow)
      (al ∘ coordinates v f p ∘ H.fixed)))

theorem demand_base (h : Adapted v f p H k S) (l : Thick ρ al) (t : u₀.small ρ) :
    ρ ∘ demand v f p H k S al u₀ =
      Implicit.run (extended H k) 0 (coordinates v f p) := by
  have z := mulVec_map ρ (S.left.map al) u₀.fast
  have y := mulVec_map ρ (S.right.map al) u₀.slow
  rw [l.twice,t.1,mulVec_zero] at z
  rw [l.twice,t.2.1,mulVec_zero] at y
  rw [extended_read,Germ.read,fast_coordinates _ _ (mem_sections.mp h.fast_mem).1,
    slow_coordinates _ _ (mem_sections.mp h.slow_mem).1,marks_coordinates,
    tests_zero h.fast_mem,tests_zero h.slow_mem]
  funext i
  rcases i with _|i
  · change ρ (al (position v k) + u₀.along) = position v k
    rw [map_add,l.split,t.2.2,add_zero]
  rcases i with i|i|i
  · exact congrFun z i
  · exact congrFun y i
  exact l.split _

set_option maxRecDepth 4096 in
theorem demand_iff (r : ρ ∘ W = coordinates v f p) :
    Implicit.run (extended H k) 0 W = demand v f p H k S al u₀ ↔
      Represents v f p H k S ρ al W u₀ := by
  rw [extended_read]
  constructor
  · intro t
    refine ⟨⟨?_,fun i => ?_⟩,⟨congrFun t (some (.inr (.inr (.inr 0)))),?_⟩,
      ⟨congrFun t (some (.inr (.inr (.inr 1)))),?_⟩,congrFun t none⟩
    · exact congrArg marksOf r
    · exact Prod.ext (congrFun t (some (.inr (.inr (.inl (i,0))))))
        (congrFun t (some (.inr (.inr (.inl (i,1))))))
    · exact funext fun i => congrFun t (some (.inl i))
    exact funext fun i => congrFun t (some (.inr (.inl i)))
  intro t
  funext i
  rcases i with _|i
  · exact t.along
  rcases i with i|i|i
  · exact congrFun t.left.2 i
  · exact congrFun t.right.2 i
  rcases i with ⟨i,j⟩|i
  · fin_cases j
    · exact congrArg Prod.fst (t.based.2 i)
    exact congrArg Prod.snd (t.based.2 i)
  fin_cases i
  · exact t.left.1
  exact t.right.1

end
end EPI.Incidence.Coble.MarkedSlice
