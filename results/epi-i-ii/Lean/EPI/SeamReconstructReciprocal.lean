import EPI.SeamReconstructReverse

/-! An isomorphism of the two overlap algebras fixing every plane function and inverting the normal ratio, also over the special fiber. -/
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

variable {d₀ d₁ : Plane K}

theorem compose_reversals {j : Face}
    {τ : Intersection S i →+* Intersection S j}
    {ψ : Intersection S j →+* Intersection S i}
    (h : Reverses S i j τ) (k : Reverses S j i ψ) :
    ψ.comp τ = RingHom.id (Intersection S i) := by
  apply ring_ext
  · rw [RingHom.comp_assoc,h.1,k.1,RingHom.id_comp]
  have r := congrArg ψ h.2
  rw [map_mul,map_one] at r
  have b := (ratio_unit S j).map ψ
  exact b.mul_right_cancel (r.trans ((mul_comm _ _).trans k.2).symm)

theorem overlap_iso (S : Expansion K m) :
    ∃ φ : Intersection S .old ≃+* Intersection S .bridge,
      Reverses S .old .bridge φ.toRingHom ∧ Reverses S .bridge .old φ.symm.toRingHom := by
  obtain ⟨τ,t⟩ := reverse_exists S .bridge
  obtain ⟨ψ,q⟩ := reverse_exists S .old
  let φ : Intersection S .old ≃+* Intersection S .bridge :=
    { toFun := τ
      invFun := ψ
      left_inv := fun x => DFunLike.congr_fun (compose_reversals t q) x
      right_inv := fun x => DFunLike.congr_fun (compose_reversals q t) x
      map_add' := map_add τ
      map_mul' := map_mul τ }
  exact ⟨φ,t,q⟩
end
end EPI.Incidence.Coble.Reconstruct
