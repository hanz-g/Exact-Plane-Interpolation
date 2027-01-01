import EPI.SeamReesChangeCocycle

/-! A criterion on ordinary equations for comparing the normal equations, with arbitrary coefficient maps into a common overlap. -/
namespace EPI.Incidence.Coble.ReesChange
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

variable {S T : Expansion K m} {φ ψ : Bin (PowerSeries K) →+* A}

def formAt (φ : Bin (PowerSeries K) →+* A) (T : Expansion K m) :=
  MvPolynomial.map φ (Seam.polynomial T.layer)

theorem form_degree (φ : Bin (PowerSeries K) →+* A) (T : Expansion K m) :
    (formAt φ T).IsHomogeneous m := (poly_hom T.layer).map φ

theorem form_value (φ : Bin (PowerSeries K) →+* A) (T : Expansion K m) :
    φ (NodeLocal.assembled T.base T.layer) =
      atPair (φ T.base) (φ (C PowerSeries.X)) (formAt φ T) :=
  map_pair ..

theorem of_charts (r : Sequence (ψ T.base) h)
    (k : φ (C PowerSeries.X) = h) (p : ψ (C PowerSeries.X) = h)
    (b₀ : φ S.base = a * ψ T.base + b * h)
    (u : φ (NodeLocal.assembled S.base S.layer) = d * ψ (NodeLocal.assembled T.base T.layer)) :
    Comparison (ψ T.base) h a b d (formAt φ S) (formAt ψ T) m := by
  refine ⟨r,form_degree ..,form_degree ..,?_⟩
  rwa [form_value,form_value,b₀,k,p] at u

theorem Comparison.equivalence (c : Comparison j h a b d P Q m)
    (l : IsUnit (σ a)) (w : IsUnit (σ d)) :
    ∃ f : {p : B × B // Locus j h Q σ p.1 p.2} ≃
      {p : B × B // Locus (a*j+b*h) h P σ p.1 p.2},
      ∀ p, (f p).val = (σ a * p.val.1 + σ b * p.val.2,p.val.2) :=
  ⟨(normalChange _ (σ b) l).subtypeEquiv (fun _ => (c.iff l w).symm),fun _ => rfl⟩

end
end EPI.Incidence.Coble.ReesChange
