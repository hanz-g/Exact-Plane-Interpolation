import EPI.SeamSpliceSeparate

/-! A complete-intersection gluing formula by reduction to the seam and coprimality of its two equations. -/
namespace EPI.Incidence.Coble.Splice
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
open EPI.Incidence.Coble.Reconstruct
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

variable {I J : Ideal A}
variable {F G D : Bin K} {S T : Expansion K m} {z : Fin 2 → K}

theorem pair_inf [IsDomain B] [DecompositionMonoid B] (k : Specialization σ h)
    (l : IsRelPrime (σ f) (σ g)) :
    pairIdeal (f*h) g = pairIdeal f g ⊓ pairIdeal h g := by
  ext x
  rw [Ideal.mem_inf]
  constructor
  · intro p
    obtain ⟨u,v,q⟩ := Ideal.mem_span_pair.mp p
    rw [pairIdeal,pairIdeal,Ideal.mem_span_pair,Ideal.mem_span_pair]
    exact ⟨⟨u*h,v,by rw [← q];ring⟩,⟨u*f,v,by rw [← q];ring⟩⟩
  rintro ⟨p,r⟩
  obtain ⟨u,v,rfl⟩ := Ideal.mem_span_pair.mp p
  have d := (pair_modulo k _ _).mp r
  rw [map_add,map_mul,map_mul] at d
  have c : σ g ∣ σ u * σ f := (dvd_add_left (dvd_mul_left _ _)).mp d
  obtain ⟨b,w⟩ := l.symm.dvd_of_dvd_mul_right c
  obtain ⟨a,rfl⟩ := k.onto b
  obtain ⟨y,t⟩ := (k.exact (u-g*a)).mp (by rw [map_sub,map_mul,w,sub_self])
  apply Ideal.mem_span_pair.mpr
  exact ⟨y,v+a*f,by linear_combination - f*t⟩
end
end EPI.Incidence.Coble.Splice
