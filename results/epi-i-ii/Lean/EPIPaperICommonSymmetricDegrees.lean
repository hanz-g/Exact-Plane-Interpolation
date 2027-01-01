import EPIPaperICommonSymmetricInfinity

/-! A degree bound on each coefficient, including the negative-degree convention, supplies exactly the transition equation at infinity. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal FastCurve EPIOneMarkedRees EPI.PolynomialJet
open EPIShared.ActualAtSitesMatrix BiranII Bridge Smoothing Seam MarkedSlice
open CentralJets PlaneBlowup
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K} {D A : Div}
variable {m : ℕ} {R S : Type u} [CommRing R] [CommRing S]

structure Reciprocal (φ : Coord f →+* S) (ρ : R →+* S) (y : S) : Prop where
  scale : y ∈ ρ.range
  constant : ∀ r : K, φ (res f (MvPolynomial.C r)) ∈ ρ.range
  affine : ∀ i, y * φ (res f (MvPolynomial.X i)) ∈ ρ.range

theorem reciprocal_entry {φ : Coord f →+* S} {ρ : R →+* S} {y : S}
    (h : Reciprocal φ ρ y) {r : S} (u : r * y = 1) {d n : ℕ} {x : Coord f} (e : x ∈ degreeSpace f d n) :
    ∃ w, φ x * r^n = r^d * ρ w := by
  by_cases b : n ≤ d
  · rw [degreeSpace,ite_eq_left b] at e
    obtain ⟨g,hg,rfl⟩ := e
    obtain ⟨w,t⟩ := regular_polynomial (φ.comp (res f).toRingHom) ρ.range
      h.scale h.constant h.affine g ((MvPolynomial.mem_restrictTotalDegree ..).mp hg)
    change ρ w = y^(d-n) * φ (res f g) at t
    refine ⟨w,?_⟩
    rw [t]
    change φ (res f g) * r^n = _
    have e₀ : r^d * y^(d-n) = r^n := by
      have b₀ : r^d = r^n * r^(d-n) := by rw [← pow_add,Nat.add_sub_of_le b]
      rw [b₀,mul_assoc,← mul_pow,u,one_pow,mul_one]
    rw [← mul_assoc,e₀,mul_comm]
  rw [degreeSpace,ite_eq_right b,Submodule.mem_bot] at e
  exact ⟨0,by rw [e,map_zero,map_zero,zero_mul,mul_zero]⟩

theorem reciprocal_shift {φ : Coord f →+* S} {ρ : R →+* S} {y : S}
    (h : Reciprocal φ ρ y) {r : S} (u : r * y = 1) {d l : ℕ} {x : Fin (m+1) → Coord f}
    (e : x ∈ boundedFamily f d l m) :
    ∃ w : Fin (m+1) → R, shift (r^l) 0 (φ ∘ x) = r^d • (ρ ∘ w) := by
  choose w r using fun i => reciprocal_entry h u (e i (Set.mem_univ i))
  refine ⟨w,funext fun i => ?_⟩
  rw [diagonal,← pow_mul,mul_comm l]
  exact r i

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
