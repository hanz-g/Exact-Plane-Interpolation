import EPIPaperIScalarThreeMarkedDimensions

/-! Pole orders zero, two and three give a basis locally. In fact the argument needs only a nonzero double zero, a simple zero and a section nonzero at the mark. -/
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
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open Module
open EPI.Elliptic.MarkedCubic
variable {E H J : InvertibleSheaf X}
variable {R : Type*} [CommRing R] [IsDomain R] [Algebra K R]

theorem pole_independence (v : Fin 3 → R) (ρ : R →ₐ[K] S)
    (nz : v 0 ≠ 0) (top : ρ (v 2) ≠ 0)
    {z a d : R} (hz : ρ z = 0) (hd : ρ d ≠ 0)
    (e : v 0 = z^2*a) (f : v 1 = z*d) : LinearIndependent K v := by
  have n : z ≠ 0 := by
    intro k
    exact nz (by rw [e,k,zero_pow (by decide : 2 ≠ 0),zero_mul])
  rw [Fintype.linearIndependent_iff]
  intro q h
  rw [Fin.sum_univ_three] at h
  have z₀ : ρ (v 0) = 0 := by rw [e,map_mul,map_pow,hz,zero_pow (by decide : 2 ≠ 0),zero_mul]
  have z₁ : ρ (v 1) = 0 := by rw [f,map_mul,hz,zero_mul]
  have b := congrArg ρ h
  simp only [map_add,_root_.map_smul,z₀,z₁,smul_zero,zero_add,map_zero] at b
  have b' := (smul_eq_zero.mp b).resolve_right top
  rw [b',zero_smul,add_zero] at h
  have r : algebraMap K R (q 0)*(z*a) + algebraMap K R (q 1)*d = 0 := by
    apply mul_left_cancel₀ n
    rw [mul_zero]
    rw [e,f,Algebra.smul_def,Algebra.smul_def] at h
    linear_combination h
  have t := congrArg ρ r
  simp only [map_add,map_mul,AlgHom.commutes,hz,zero_mul,mul_zero,zero_add,map_zero] at t
  have t' := (map_eq_zero_iff _ (algebraMap K S).injective).mp
    ((mul_eq_zero.mp t).resolve_right hd)
  rw [t',zero_smul,add_zero] at h
  intro i
  fin_cases i
  · exact (smul_eq_zero.mp h).resolve_right nz
  · exact t'
  · exact b'

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
