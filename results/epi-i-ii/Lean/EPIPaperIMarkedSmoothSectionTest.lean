import EPIPaperIMarkedSmoothBuildup
import EPIPaperIMarkedSmoothIndependent

/-! Primitivity is a test on actual H⁰ of the marked line bundle, using its polynomial on the affine plane. -/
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

attribute [local instance] RingHom.ker_isPrime

abbrev jetMatrix (b : Ten → A × A) (a : Div) :=
  LinearMap.toMatrix' (jetRows a b)

def PrimitiveSection (b : Ten → A × A) (a : Div) (ρ : A →+* K) : Prop :=
  ∃ (t : Separated (coordinates b)) (s : Γ(Hartogs.strict b a,⊤)),
    ρ ∘ columnOf t a s ≠ 0

theorem primitive_section (t : Separated (coordinates b)) (ρ : A →+* K) (a : Div) :
    PrimitiveVector ρ (jetMatrix b a) ↔ PrimitiveSection b a ρ := by
  constructor
  · rintro ⟨z,r,h⟩
    rw [jetMatrix,LinearMap.toMatrix'_mulVec] at h
    obtain ⟨s,u⟩ := (kernelEquiv t a).surjective ⟨z,h⟩
    have q : columnOf t a s = z := congrArg Subtype.val u
    exact ⟨t,s,by rw [q];exact r⟩
  rintro ⟨d,s,w⟩
  refine ⟨_,w,?_⟩
  rw [jetMatrix,LinearMap.toMatrix'_mulVec]
  exact columnOf_mem d a s

theorem pivot_at (h : Panel v a i M) : Pivot (jetMatrix v a) i := by
  intro x u r
  rw [jetMatrix,LinearMap.toMatrix'_mulVec] at r
  have z : Resolved v i M 0 x 0 := ⟨u,by rw [r,Matrix.mulVec_zero]⟩
  exact (z.unique (z':=0) (t':=0) ⟨rfl,by rw [map_zero,Matrix.mulVec_zero]⟩
    h.bijective.1).1

end
end EPI.Incidence.Coble.MarkedSmooth
