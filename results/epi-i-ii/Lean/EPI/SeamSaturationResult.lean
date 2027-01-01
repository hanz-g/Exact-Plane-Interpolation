import EPI.SeamSaturationTangent

/-! Saturation over the integral disc follows from exact order on the geometric generic fibre, without discarding any vertical components of the special fibre. -/
namespace EPI.Incidence.Coble.Saturation
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
variable {R S : Type u} [CommRing R] [CommRing S] {a b : R} {n : ℕ}
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Bridge

variable {K : Type u} [Field K] {m l : ℕ}

theorem from_generic [Infinite K] {p : K × K} {q : Bin K} (t : ExactOrder p q m)
    (i : Fin 2) (σ : R →+* K) {T : Bin R} (u : MvPolynomial.map σ T = strict p i m q) :
    ¬ X 0 ∣ T := by
  intro h
  have v := map_dvd (MvPolynomial.map σ) h
  rw [map_X,u] at v
  exact primitive t i v

theorem geometric_cancel [CharZero K] {p : Geometric K × Geometric K} {q : Bin (Geometric K)}
    (t : ExactOrder p q m) (i : Fin 2) {T : NodeLocal.Expansion K l} (u : genericOf T = strict p i m q) :
    Cancels (X 0) (whole T) :=
  prime_cancel prime_X (from_generic t i (genericMap K) u)

theorem geometric_closure [CharZero K] {p : Geometric K × Geometric K} {q : Bin (Geometric K)}
    (t : ExactOrder p q m) (i : Fin 2) {T : NodeLocal.Expansion K l} (u : genericOf T = strict p i m q) :
    close (principal (X 0 ^ m * whole T)) (principal (X 0 : Bin (PowerSeries K))).support.compl =
      principal (whole T) := principal_closure (geometric_cancel t i u) m

end
end EPI.Incidence.Coble.Saturation
