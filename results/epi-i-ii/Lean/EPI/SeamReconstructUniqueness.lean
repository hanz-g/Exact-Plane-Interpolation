import EPI.SeamReconstructLocalize

/-! Isomorphisms over the original base by testing against the two presenting rings themselves. -/
namespace EPI.Incidence.Coble.Reconstruct
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.SeamAffine
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

variable {d₀ : Bin K} {i : Face}

variable {p : Plane K →+* A} {ρ : Ambient K →+* A}

def OverMap (u : A →+* B) (v : A →+* R) :=
  ∃! ψ : B →+* R, ψ.comp u = v

theorem by_universal_property (u : A →+* B) (v : A →+* R)
    (l : OverMap u u) (r : OverMap v v) (a : OverMap u v) (b : OverMap v u) :
    ∃ e : B ≃+* R, (∀ x, e (u x) = v x) ∧ ∀ x, e.symm (v x) = u x := by
  obtain ⟨f,t,_⟩ := a
  obtain ⟨g,h,_⟩ := b
  have s : g.comp f = RingHom.id B :=
    ExistsUnique.unique l (by rw [RingHom.comp_assoc,t,h]) (RingHom.id_comp _)
  have k : f.comp g = RingHom.id R :=
    ExistsUnique.unique r (by rw [RingHom.comp_assoc,h,t]) (RingHom.id_comp _)
  let e : B ≃+* R :=
    { toFun := f
      invFun := g
      left_inv := fun x => DFunLike.congr_fun s x
      right_inv := fun x => DFunLike.congr_fun k x
      map_mul' := map_mul f
      map_add' := map_add f }
  exact ⟨e,fun _ => DFunLike.congr_fun t _,fun _ => DFunLike.congr_fun h _⟩

theorem hyper_open {φ : A →+* R} (p : IsUnit (φ d)) (a : φ f = 0) :
    OverMap (localized f d) φ :=
  extend_unique p (hypersurface_lift a)

theorem hyper_zero (f d : A) : localized f d f = 0 :=
  restrict_zero (σ:=hypMap f) _ (Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _)))
end
end EPI.Incidence.Coble.Reconstruct
