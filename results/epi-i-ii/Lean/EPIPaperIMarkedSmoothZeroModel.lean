import EPIPaperIMarkedSmoothUniversalSections
import EPIPaperIMarkedSmoothDeterminantal

/-! Degree zero of any free model that commutes with base change determines the same scheme, including nilpotents. -/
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

def ComputesZero (v : Ten → K × K) (a : Div)
    {ι κ : Type*} [Fintype ι] (D : Matrix κ ι (Base v)) : Prop :=
  ∀ {S : Type u} [CommRing S] (σ : Base v →+* S),
    Nonempty (LinearMap.ker (D.map σ).mulVecLin ≃ₗ[S]
      Γ(Hartogs.strict (reduceMarks σ (family v)) a,⊤))

theorem jets_compute (e : Function.Injective v) (a : Div) :
    ComputesZero v a (jetMatrix (family v) a) := by
  intro S _ σ
  rw [show ((jetMatrix (family v) a).map σ).mulVecLin =
      jetRows a (reduceMarks σ (family v)) by
    rw [jetMatrix,jet_map]
    exact LinearMap.ext (LinearMap.toMatrix'_mulVec _)]
  exact ⟨(kernelEquiv (universal_apart e σ) a).symm⟩

structure Determinantal (v : Ten → K × K) (a : Div) : Prop where
  defines : Defines (origin v) (sectionTest v a) (near v a)
  computes : ComputesZero v a (jetMatrix (family v) a)
  allSections : ∀ {S : Type u} [CommRing S] (σ : Base v →+* S),
    Nonempty (Γ(Hartogs.strict (reduceMarks σ (family v)) a,⊤) ≃ₗ[S]
      ↥((near v a).map σ).annihilator)
  invariant : ∀ {m n : ℕ} (D : Matrix (Fin n) (Fin m) (Base v)),
    ComputesZero v a D → maximal D = near v a

theorem determinantal (e : Function.Injective v) (h : Panel v a i M)
    (b : Defines (origin v) (sectionTest v a) (near v a)) :
    Determinantal v a := by
  have j : ∀ {S : Type u} [CommRing S] (σ : Base v →+* S),
      Nonempty (Γ(Hartogs.strict (reduceMarks σ (family v)) a,⊤) ≃ₗ[S]
        ↥((near v a).map σ).annihilator) := by
    intro S _ σ
    obtain ⟨E,_⟩ := universal_sections e h σ
    exact ⟨E⟩
  refine ⟨b,jets_compute e a,j,?_⟩
  intro m n D c
  apply detected (taken _ (atMarks_surj v)) (local_unit v) b.closed
  intro S _ σ
  obtain ⟨F⟩ := c σ
  obtain ⟨E⟩ := j σ
  exact ⟨F.trans E⟩

end
end EPI.Incidence.Coble.MarkedSmooth
