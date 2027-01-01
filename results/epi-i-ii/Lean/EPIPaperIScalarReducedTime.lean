import EPIPaperIScalarAffineRoofGenerator

/-! A reduced special fibre makes the time equation square-free along a principal integral component. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u

variable {X Y Z : Scheme.{u}} {U V : X.Opens}
open EPI.Incidence.Coble.Copies (SpecOf)
open EPI.Incidence.Coble
variable {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]



theorem simple_time [IsDomain R] [IsReduced S] [IsDomain B]
    (f : R →+* S) (g : R →+* B) (x u : R) (nx : x ≠ 0)
    (hf : RingHom.ker f = Ideal.span {x}) (hg : RingHom.ker g = Ideal.span {u})
    (h : g x = 0) :
    Prime u ∧ ∃ t : R, x = u*t ∧ ¬ u ∣ t := by
  have f0 : f x = 0 := by
    rw [← RingHom.mem_ker,hf,Ideal.mem_span_singleton]
  rw [← RingHom.mem_ker,hg,Ideal.mem_span_singleton] at h
  obtain ⟨t,ht⟩ := h
  have nu : u ≠ 0 := left_ne_zero_of_mul (ht ▸ nx : u*t ≠ 0)
  have nt : t ≠ 0 := right_ne_zero_of_mul (ht ▸ nx : u*t ≠ 0)
  have p := (Ideal.span_singleton_prime nu).mp (hg ▸ RingHom.ker_isPrime g)
  refine ⟨p,t,ht,?_⟩
  rintro ⟨k,hk⟩
  have z : f t = 0 := by
    apply IsReduced.eq_zero
    refine ⟨2,?_⟩
    have e : t^2 = x*k := by rw [ht,hk]; ring
    rw [← map_pow,e,map_mul,f0,zero_mul]
  rw [← RingHom.mem_ker,hf,Ideal.mem_span_singleton] at z
  obtain ⟨c,hc⟩ := z
  apply p.not_isUnit
  apply isUnit_of_dvd_one
  exact ⟨c,mul_left_cancel₀ nt (by rw [mul_one,← mul_assoc,mul_comm t,← ht]; exact hc)⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
