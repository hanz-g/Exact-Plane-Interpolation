import EPIMarkedKernelEquiv
import EPIPaperIMarkedSmoothNormalized
import EPIPaperIOrdinarySections

/-! The ten sections stay disjoint over every local lifting test, including nonreduced rings. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential

open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.Hartogs EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.PlaneBase
open EPI.PolynomialJet
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}

attribute [local instance] Hartogs.over
variable {A : Type u} [CommRing A] {b : Ten → A × A}
variable {ρ : A →+* K} {al : K →+* A}
variable {d : ℕ} {a : Div} {i : CoeffCol a} {M : Complement K a d}

theorem stays_apart (e : Function.Injective v) (u : ∀ x, ρ x ≠ 0 → IsUnit x)
    (r : reduceMarks ρ b = v) : Separated (coordinates b) := by
  have h := Hartogs.separate e
  rw [← r] at h
  intro j k n
  obtain ⟨i,t⟩ := h n
  refine ⟨i,u _ ?_⟩
  rw [map_sub]
  fin_cases i <;> exact (isUnit_iff_ne_zero.mp t)

theorem lift_sections (h : Panel v a i M) (m : f ∈ sections v a)
    (c : pack _ f i ≠ 0) (l : ∀ x, ρ (al x) = x)
    (u : ∀ x, ρ x ≠ 0 → IsUnit x) (r : reduceMarks ρ b = v) (t : Separated (coordinates b)) :
    jump a b = ⊥ ↔ ∃! s : Γ(Hartogs.strict b a,⊤),
      columnOf t a s i = al (pack _ f i) ∧ ρ ∘ columnOf t a s = pack _ f := by
  rw [normalized (u (al (pack _ f i)) (by rwa [l])) (h.lift l u r)]
  constructor
  · rintro ⟨y,⟨p,q⟩,g⟩
    obtain ⟨s,hs⟩ := (kernelEquiv t a).surjective ⟨y,q⟩
    have w : columnOf t a s = y := congrArg Subtype.val hs
    refine ⟨s,⟨(congrFun w _).trans p,(congrArg (ρ ∘ ·) w).trans (reduction h m l r p q)⟩,?_⟩
    rintro S ⟨x,_⟩
    apply (kernelEquiv t a).injective
    exact Subtype.ext ((g _ ⟨x,columnOf_mem t a S⟩).trans w.symm)
  rintro ⟨s,⟨x,_⟩,g⟩
  refine ⟨_,⟨x,columnOf_mem t a s⟩,?_⟩
  rintro y ⟨p,q⟩
  obtain ⟨S,k⟩ := (kernelEquiv t a).surjective ⟨y,q⟩
  have w : columnOf t a S = y := congrArg Subtype.val k
  exact w.symm.trans (congrArg (columnOf t a) (g S (⟨(congrFun w _).trans p,(congrArg (ρ ∘ ·) w).trans (reduction h m l r p q)⟩)))

end
end EPI.Incidence.Coble.MarkedSmooth
