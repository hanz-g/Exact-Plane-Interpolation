import EPIPaperISexticOriginalCobleDVRActualGammaAFrameUnitSections
import EPIPaperISexticOriginalCobleDVRSecondGammaACommonAxisCoefficients
import EPIPaperISexticOriginalCobleDVRSecondAxisEulerRowsOnActualOverlap

/-! The two actual chosen Γ_A Euler rows have common square scale on
every physical smaller affine. Both rows are restrictions of the same
native D record and its precise reciprocal generator. The scaling y is
the original projected binary X/Z on that very centre quotient. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees HomogeneousLocalization BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev B := originalCobleActualGammaAFiniteEulerRing K (C K)
private abbrev ψ := originalCobleActualGammaAFiniteEulerCoeff K (C K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev d := originalCobleDVRSelectedReesDenominator K (v K) (C K).t (1 : Plane K)
private abbrev τ := originalCobleDVRReesAwayCoeff K (v K) (d K) (MvPolynomial.C (PowerSeries.X : PowerSeries K))
private abbrev J (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev q (V : (Y K).affineOpens) := Ideal.Quotient.mk (J K V)
private abbrev S := Proj (grade K)

theorem originalCobleDVRActualGammaA_same_frame_common_euler_rows
    (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A)
    (W : (S K).Opens) (hW : ⊤≤(originalCobleDVRSecondAxisNativeToBinary K (v K) V) ⁻¹ᵁ W)
    (hX : W≤Proj.basicOpen (grade K) (coordX K))
    (hZ : W≤Proj.basicOpen (grade K) (coordZ K)) :
    let L := (originalCobleDVRSecondAffineRestriction K (v K) hV).hom.comp
      (originalCobleDVRActualGammaAFrameUnitSection K A)
    let g := A.α*A.g+A.b*τ K
    let G := L g
    let Ginf := L (A.y^4*g+A.y^2*τ K)
    let y := L A.y
    let t := L (τ K)
    ∃ x : Γ(Y K,V.val),
      q K V x=originalCobleDVRSecondAxisNativePolyRead K (v K) V W hW 0 hX Polynomial.X ∧
      q K V y=originalCobleDVRSecondAxisNativePolyRead K (v K) V W hW 1 hZ Polynomial.X ∧
      (x^2*Ginf-t)-y^2*G∈(J K V)^2 ∧
      Ginf-y^2*(t+y^2*G)∈(J K V)^2 ∧ IsUnit (q K V (y^2)) := by
  let L := (originalCobleDVRSecondAffineRestriction K (v K) hV).hom.comp
    (originalCobleDVRActualGammaAFrameUnitSection K A)
  let g := A.α*A.g+A.b*τ K
  let G := L g
  let Ginf := L (A.y^4*g+A.y^2*τ K)
  let y := L A.y
  let t := L (τ K)
  obtain ⟨r,hr,hRead,_,hy,_⟩ := originalCobleDVRActualGammaAFrameUnitSection_common_affine_coefficients K A V hV
  obtain ⟨_,_,hy'⟩ := originalCobleDVRSecondGammaACommonFiniteAxisCoefficients K (v K) V r hr W hW hZ
  have hy₀ : q K V y=originalCobleDVRSecondAxisNativePolyRead K (v K) V W hW 1 hZ Polynomial.X :=
    hy.trans hy'.symm
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective
    (originalCobleDVRSecondAxisNativePolyRead K (v K) V W hW 0 hX Polynomial.X)
  have hxy : q K V x*q K V y=1 :=
    (congrArg₂ (· * ·) hx hy₀).trans
      (originalCobleDVRSecondAxisNative_actual_reciprocal_coordinates K (v K) V W hW hX hZ)
  have hm : x*y-1∈J K V := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub,map_mul,map_one,hxy,sub_self])
  have hτ : ψ K (τ K)=0 := RingHom.mem_ker.mp
    ((congrArg (fun I : Ideal (B K) => τ K∈I) A.kernel).mpr
      (Ideal.subset_span (Set.mem_insert _ _)))
  have ht : t∈J K V := Ideal.Quotient.eq_zero_iff_mem.mp
    ((hRead (τ K)).trans ((congrArg r hτ).trans (map_zero r)))
  have hG : G∈J K V := Ideal.Quotient.eq_zero_iff_mem.mp
    ((hRead g).trans ((congrArg r (RingHom.mem_ker.mp A.corrected_mem)).trans (map_zero r)))
  have hg : Ginf=y^4*G+y^2*t :=
    (map_add L _ _).trans (congrArg₂ (· + ·)
      ((map_mul L _ _).trans (congrArg (fun z => z*G) (map_pow L _ _)))
      ((map_mul L _ _).trans (congrArg (fun z => z*t) (map_pow L _ _))))
  have hg' : Ginf-(y^4*G+y^2*t)∈(J K V)^2 :=
    (congrArg (·∈(J K V)^2) (sub_eq_zero.mpr hg)).mpr ((J K V)^2).zero_mem
  exact ⟨x,hx,hy₀,originalCobleDVRSecond_axis_Euler_pencil_common_scale_mod_square K (v K) V
    t Ginf G x y ht hG hm hg'⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
