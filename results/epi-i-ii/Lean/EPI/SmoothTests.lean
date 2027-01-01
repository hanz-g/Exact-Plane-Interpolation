import EPI.SmoothUniversal

/-! Global row values over a field coincide with the old marked polynomial tests. Exact vanishing is equivalent to the corresponding section conditions. -/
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


variable {a : Div}

theorem tests_iff :
    tests a v j = 0 ↔ ∀ i, j ∈ markedIdeal (v i) ^ (ordersOf a i) := by
  constructor
  · intro z i
    rw [marked_iff]
    intro r s h
    obtain ⟨k,y⟩ := slot_exists (n:=ordersOf a i) (d:=EPI.PolynomialJet.index r s)
      (by rwa [index_degree])
    rw [← y,← atPoint_eq]
    exact congrFun z ⟨i,k⟩
  intro h
  funext i
  rw [tests,atPoint_eq]
  exact low (h i.1) _ (by rw [slot_degree];exact i.2.1.isLt)

theorem tests_zero (h : j ∈ sections v a) : tests a v j = 0 :=
  tests_iff.mpr (mem_sections.mp h).2

theorem old_iff : s.old = 0 ↔ tests J s.sites s.sextic = 0 ∧
    ∀ i : Fin 11, tests (Seam.layer (i.val+1) 0) s.sites (s.layers i.succ) = 0 := by
  constructor
  · intro b
    exact ⟨funext fun i => congrFun b (.inl i),fun i => funext fun k => congrFun b (.inr ⟨i,k⟩)⟩
  rintro ⟨h,t⟩
  funext r
  rcases r with i|⟨i,k⟩
  · exact congrFun h i
  exact congrFun (t i) k

theorem old_zero (h : s.sextic ∈ sections s.sites J)
    (l : ∀ i, s.layers i ∈ sections s.sites (Seam.layer i.val 0)) : s.old = 0 :=
  old_iff.mpr ⟨tests_zero h,fun i => tests_zero (l i.succ)⟩

theorem member (k : Bounded s) (l : s.old = 0) : s.sextic ∈ sections s.sites J :=
  mem_sections.mpr ⟨k.degree,tests_iff.mp (old_iff.mp l).1⟩

theorem layers_member (k : Bounded s) (l : s.old = 0) (i : Levels) :
    s.layers i ∈ sections s.sites (Seam.layer i.val 0) := by
  apply mem_sections.mpr
  refine ⟨by simpa only [Seam.layer,systemClass,Int.toNat_natCast] using k.layers i,?_⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · intro j
    simp [Seam.layer,systemClass,ordersOf]
  exact tests_iff.mp ((old_iff.mp l).2 i)

end
end EPI.Incidence.Coble.Smoothing
