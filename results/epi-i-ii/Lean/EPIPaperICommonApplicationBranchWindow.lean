import EPIPaperICommonApplicationMarkedSlope

/-! Lift the normalized parameter to the original separated radial chart with the exact evaluation at the mark -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open scoped AlgebraicGeometry Matrix
universe u
variable {K S A : Type u} [Field K] [CommRing S] [Algebra K S] [CommRing A]
variable {v : Fin 2 → K} {φ : Polys K →ₐ[K] S} {ε : S →+* K}
    {D p : S} {y : Fin 2 → S} {i : Fin 2}
variable {W : Ten → Fin 2 → K} {j : Ten}
theorem BranchFactor.window
    (d : BranchFactor (W j) φ ε D p y) (nz : ε (y i) ≠ 0)
    (L : ProjectiveMarks.Window W j) :
    let Z := Localization.Away (chartDen φ D y i L)
    let α := algebraMap S Z
    ∃ (σ : RingOf L i →+* Z) (e : Z →+* K), e.comp α = ε ∧
      (σ.comp (restrictRing L i)).comp (radial (W j) i) = α.comp φ.toRingHom ∧
      e.comp (σ.comp (restrictRing L i)) = MvPolynomial.eval ![0, ε (y i.rev) / ε (y i)] := by
  intro Z α
  let m := chartDen φ D y i L
  have h₀ : ε (φ L.mask) = 1 := (RingHom.congr_fun d.point L.mask).trans L.one
  have hu : IsUnit (ε m) := by
    rw [show m = D * y i * φ L.mask from rfl,map_mul,map_mul,h₀,mul_one]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero d.front nz)
  let e : Z →+* K := IsLocalization.Away.lift m hu
  have l : e.comp α = ε := IsLocalization.Away.lift_comp (S:=Z) (g:=ε) m hu
  have hm : IsUnit (α D * α (y i) * α (φ L.mask)) := by
    rw [← map_mul,← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (S:=Z) m
  have hd := isUnit_of_mul_isUnit_left hm
  obtain ⟨ρ,hρ,a⟩ := d.plane_chart α e l (isUnit_of_mul_isUnit_left hd)
    (isUnit_of_mul_isUnit_right hd)
  have hL : ρ (filterPoly L i) = α (φ L.mask) := RingHom.congr_fun hρ L.mask
  have n : IsUnit (ρ (filterPoly L i)) := hL.symm ▸ isUnit_of_mul_isUnit_right hm
  let σ : RingOf L i →+* Z := IsLocalization.Away.lift (filterPoly L i) n
  have hσ : σ.comp (restrictRing L i) = ρ :=
    IsLocalization.Away.lift_comp (S:=RingOf L i) (g:=ρ) (filterPoly L i) n
  exact ⟨σ,e,l,by rw [hσ,hρ],by rw [hσ,a]⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
