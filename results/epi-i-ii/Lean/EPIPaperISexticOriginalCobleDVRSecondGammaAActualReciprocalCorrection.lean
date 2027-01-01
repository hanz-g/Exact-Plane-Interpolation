import EPIPaperISexticOriginalCobleDVRSecondGammaACommonAxisCoefficients
import EPIPaperISexticOriginalCobleDVRSecondWPhysicalAxisEuler
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-! On the true common binary-coordinate opening of an actual native
Γ quotient, the two polynomial reads have identical constants from K.
Consequently the actual finite and reciprocal marked correction
numerators and units satisfy the Euler correction transform in that
same quotient ring (no fraction field replacement). -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory HomogeneousLocalization
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev S := Proj (grade K)
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev f (U : (Y K v).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K v U
private abbrev X (i : Fin 2) : Poly K := MvPolynomial.X i
private abbrev Z (i : Fin 2) := Proj.basicOpen (grade K) (X K i)
omit [CharZero K] [IsAlgClosed K] in
private theorem hx (i : Fin 2) : X K i∈grade K 1 := MvPolynomial.isHomogeneous_X _ _
omit [CharZero K] [IsAlgClosed K] in
private theorem hc (a : K) : (MvPolynomial.C a : Poly K)∈grade K 0 :=
  MvPolynomial.isHomogeneous_C (σ := Fin 2) a

private theorem native_poly_read_C_degZero
    (U : (Y K v).affineOpens) (V : (S K).Opens) (hV : ⊤≤(f K v U) ⁻¹ᵁ V)
    (i : Fin 2) (hi : V≤Z K i) (a : K) :
    originalCobleDVRSecondAxisNativePolyRead K v U V hV i hi (Polynomial.C a) =
      originalCobleDVRSecondAxisNativeRead K v U V hV
        (originalCobleGammaBinaryHomogeneousCoeff K i 0 (MvPolynomial.C a) (hc K a) V hi) := by
  let σ := originalCobleDVRSecondAxisNativeChartRead K v U V hV i hi
  change σ (standardBinaryHomogenizeChart K i (Polynomial.C a)) =
    σ (Away.mk (grade K) (hx K i) 0 (MvPolynomial.C a) (hc K a))
  have hM : Away.mk (grade K) (hx K i) 0 (MvPolynomial.C a) (hc K a) =
      algebraMap K (standardBinaryChartRing K i) a :=
    Away.mk_zero_eq_algebraMap (hx K i) a
  exact congrArg σ ((Polynomial.eval₂_C _ _).trans hM.symm)

theorem originalCobleDVRSecondAxisNativePolyRead_same_constants
    (U : (Y K v).affineOpens) (V : (S K).Opens) (hV : ⊤≤(f K v U) ⁻¹ᵁ V)
    (hX : V≤Z K 0) (hZ : V≤Z K 1) (a : K) :
    originalCobleDVRSecondAxisNativePolyRead K v U V hV 0 hX (Polynomial.C a) =
      originalCobleDVRSecondAxisNativePolyRead K v U V hV 1 hZ (Polynomial.C a) := by
  let σ := originalCobleDVRSecondAxisNativeRead K v U V hV
  let b₀ := originalCobleGammaBinaryHomogeneousCoeff K 0 0 (MvPolynomial.C a) (hc K a) V hX
  let b₁ := originalCobleGammaBinaryHomogeneousCoeff K 1 0 (MvPolynomial.C a) (hc K a) V hZ
  have hb : b₀=b₁ := by
    simpa only [pow_zero,one_mul] using originalCobleGammaBinary_actual_degree_transition K 0
      (MvPolynomial.C a) (hc K a) V hX hZ
  exact (native_poly_read_C_degZero K v U V hV 0 hX a).trans
    ((congrArg σ hb).trans (native_poly_read_C_degZero K v U V hV 1 hZ a).symm)

theorem native_Euler_reciprocal_correction_in_same_ring
    {R : Type u} [CommRing R] (x y a b c r₀ r₁ : R) (d₀ d₁ : Rˣ)
    (hxy : x*y=1)
    (hd₀ : (d₀ : R)=(y-a)*(y-b)*(y-c))
    (hd₁ : (d₁ : R)=(1-a*x)*(1-b*x)*(1-c*x))
    (hr₀ : r₀*(d₀ : R)=y-(a+b+c))
    (hr₁ : r₁*(d₁ : R)=-(a*b+a*c+b*c)+a*b*c*x) :
    r₁=y^4*r₀-y^2 := by
  have hfactor (e : R) : 1-e*x=x*(y-e) := by rw [mul_sub,hxy,mul_comm x e]
  have hd : (d₁ : R)=x^3*(d₀ : R) := by
    rw [hd₁,hd₀,hfactor a,hfactor b,hfactor c]
    ring
  have h₄ : y^4*x^3=y := by
    calc
      _ = y*(x*y)^3 := by ring
      _ = _ := by rw [hxy,one_pow,mul_one]
  have h₂ : y^2*x^3=x := by
    calc
      _ = x*(x*y)^2 := by ring
      _ = _ := by rw [hxy,one_pow,mul_one]
  have hy₃ : x*y^3=y^2 := by
    calc
      _ = (x*y)*y^2 := by ring
      _ = _ := by rw [hxy,one_mul]
  have hy₂ : x*y^2=y := by
    calc
      _ = (x*y)*y := by ring
      _ = _ := by rw [hxy,one_mul]
  apply d₁.isUnit.mul_right_cancel
  calc
    _ = -(a*b+a*c+b*c)+a*b*c*x := hr₁
    _ = y*(y-(a+b+c))-x*(d₀ : R) := by
      rw [hd₀]
      symm
      calc
        _ = y*(y-(a+b+c))-(x*y^3-(a+b+c)*(x*y^2)+(a*b+a*c+b*c)*(x*y)-a*b*c*x) := by ring
        _ = _ := by rw [hy₃,hy₂,hxy]; ring
    _ = y*(r₀*(d₀ : R))-x*(d₀ : R) := congrArg (fun z => y*z-x*(d₀ : R)) hr₀.symm
    _ = (y^4*x^3)*(r₀*(d₀ : R))-(y^2*x^3)*(d₀ : R) :=
      (congrArg₂ (· - ·) (congrArg (fun z => z*(r₀*(d₀ : R))) h₄.symm)
        (congrArg (fun z => z*(d₀ : R)) h₂.symm))
    _ = (y^4*r₀-y^2)*(d₁ : R) := by rw [hd]; ring

theorem originalCobleDVRSecondAxisNative_actual_reciprocal_correction
    (U : (Y K v).affineOpens) (V : (S K).Opens) (hV : ⊤≤(f K v U) ⁻¹ᵁ V)
    (hX : V≤Z K 0) (hZ : V≤Z K 1) (d₀ d₁ : (D K v U)ˣ)
    (hd₀ : (d₀ : D K v U)=
      originalCobleDVRSecondAxisNativeRead K v U V hV (originalCobleGammaEulerPoleValue K 1 0 V hZ) *
      originalCobleDVRSecondAxisNativeRead K v U V hV (originalCobleGammaEulerPoleValue K 1 1 V hZ) *
      originalCobleDVRSecondAxisNativeRead K v U V hV (originalCobleGammaEulerPoleValue K 1 2 V hZ))
    (hd₁ : (d₁ : D K v U)=
      originalCobleDVRSecondAxisNativeRead K v U V hV (originalCobleGammaEulerPoleValue K 0 0 V hX) *
      originalCobleDVRSecondAxisNativeRead K v U V hV (originalCobleGammaEulerPoleValue K 0 1 V hX) *
      originalCobleDVRSecondAxisNativeRead K v U V hV (originalCobleGammaEulerPoleValue K 0 2 V hX)) :
    let F := originalCobleDVRSecondAxisNativePolyRead K v U V hV 1 hZ
    let G := originalCobleDVRSecondAxisNativePolyRead K v U V hV 0 hX
    let y := F Polynomial.X
    let r₀ := F (originalCobleDVRSecondAxisEulerNumerator K false)*(↑(d₀⁻¹) : D K v U)
    let r₁ := G (originalCobleDVRSecondAxisEulerNumerator K true)*(↑(d₁⁻¹) : D K v U)
    r₁=y^4*r₀-y^2 := by
  let Fp : K[X] →+* D K v U := originalCobleDVRSecondAxisNativePolyRead K v U V hV 1 hZ
  let Gp : K[X] →+* D K v U := originalCobleDVRSecondAxisNativePolyRead K v U V hV 0 hX
  let aK : K := originalCobleEulerPoleParameter K 0
  let bK : K := originalCobleEulerPoleParameter K 1
  let cK : K := originalCobleEulerPoleParameter K 2
  let x := Gp Polynomial.X
  let y := Fp Polynomial.X
  let a := Fp (Polynomial.C aK)
  let b := Fp (Polynomial.C bK)
  let c := Fp (Polynomial.C cK)
  let r₀ := Fp (originalCobleDVRSecondAxisEulerNumerator K false)*(↑(d₀⁻¹) : D K v U)
  let r₁ := Gp (originalCobleDVRSecondAxisEulerNumerator K true)*(↑(d₁⁻¹) : D K v U)
  have hc (z : K) : Gp (Polynomial.C z)=Fp (Polynomial.C z) :=
    originalCobleDVRSecondAxisNativePolyRead_same_constants K v U V hV hX hZ z
  have hP₀ (i : Fin 3) := originalCobleDVRSecondAxisNativePole_finite K v U V hV hZ i
  have hP₁ (i : Fin 3) := originalCobleDVRSecondAxisNativePole_reciprocal K v U V hV hX i
  have hD₀ : (d₀ : D K v U)=(y-a)*(y-b)*(y-c) := by
    rw [hd₀,hP₀ 0,hP₀ 1,hP₀ 2]
    change Fp (Polynomial.X-Polynomial.C aK)*Fp (Polynomial.X-Polynomial.C bK)*
      Fp (Polynomial.X-Polynomial.C cK) =
      (Fp Polynomial.X-Fp (Polynomial.C aK))*(Fp Polynomial.X-Fp (Polynomial.C bK))*
        (Fp Polynomial.X-Fp (Polynomial.C cK))
    simp only [map_sub]
  have hD₁ : (d₁ : D K v U)=(1-a*x)*(1-b*x)*(1-c*x) := by
    rw [hd₁,hP₁ 0,hP₁ 1,hP₁ 2]
    change Gp (1-Polynomial.C aK*Polynomial.X)*Gp (1-Polynomial.C bK*Polynomial.X)*
      Gp (1-Polynomial.C cK*Polynomial.X) =
      (1-Fp (Polynomial.C aK)*Gp Polynomial.X)*(1-Fp (Polynomial.C bK)*Gp Polynomial.X)*
        (1-Fp (Polynomial.C cK)*Gp Polynomial.X)
    simp only [map_sub,map_one,map_mul,hc]
  have hn₀ : Fp (originalCobleDVRSecondAxisEulerNumerator K false)=y-(a+b+c) := by
    change Fp (Polynomial.X-Polynomial.C (aK+bK+cK)) =
      Fp Polynomial.X-(Fp (Polynomial.C aK)+Fp (Polynomial.C bK)+Fp (Polynomial.C cK))
    simp only [map_sub,map_add]
  have hn₁ : Gp (originalCobleDVRSecondAxisEulerNumerator K true)=-(a*b+a*c+b*c)+a*b*c*x := by
    change Gp (Polynomial.C (-(aK*bK+aK*cK+bK*cK))+
      Polynomial.C (aK*bK*cK)*Polynomial.X) =
      -(Fp (Polynomial.C aK)*Fp (Polynomial.C bK)+Fp (Polynomial.C aK)*Fp (Polynomial.C cK)+
        Fp (Polynomial.C bK)*Fp (Polynomial.C cK))+
        Fp (Polynomial.C aK)*Fp (Polynomial.C bK)*Fp (Polynomial.C cK)*Gp Polynomial.X
    simp only [map_add,map_mul,map_neg,hc]
  have hr₀ : r₀*(d₀ : D K v U)=y-(a+b+c) := by
    change Fp (originalCobleDVRSecondAxisEulerNumerator K false)*(↑(d₀⁻¹) : D K v U)*(d₀ : D K v U)=_
    rw [mul_assoc,Units.inv_mul,mul_one]
    exact hn₀
  have hr₁ : r₁*(d₁ : D K v U)=-(a*b+a*c+b*c)+a*b*c*x := by
    change Gp (originalCobleDVRSecondAxisEulerNumerator K true)*(↑(d₁⁻¹) : D K v U)*(d₁ : D K v U)=_
    rw [mul_assoc,Units.inv_mul,mul_one]
    exact hn₁
  exact native_Euler_reciprocal_correction_in_same_ring x y a b c r₀ r₁ d₀ d₁
    (originalCobleDVRSecondAxisNative_actual_reciprocal_coordinates K v U V hV hX hZ)
    hD₀ hD₁ hr₀ hr₁

end EPIPaperISexticProj.E0AlgebraicSpecialization
