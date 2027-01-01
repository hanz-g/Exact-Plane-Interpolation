import EPINativeCartierRationalRatio
import EPINativeCartierWeilNormalComparison
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Germ

/-! A native section generating the actual Cartier line at a prime
attains the exact allowed valuation of its Weil divisor. A
uniformizer power of that order is a section near the prime by the
official Weil germ theorem, and must be a regular multiple of the
same generating section. This is local and requires no basis
spanning hypothesis or moving-system assumption. -/
namespace EPI.NativeCartierGeneratingSectionOrder
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules SchemeWeilDivisor
open EPI.NativeCartierRationalSectionBasis EPI.NativeCartierRationalRatio
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_cartier_generating_section_order
    {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [IsNormalScheme X] [X.Over (Spec (CommRingCat.of k))] [Nonempty (⊤ : X.Opens)]
    (D : Scheme.CartierDivisor X) (s : Γ(D.sheaf,⊤)) (η : CodimensionOnePoint X)
    (hs : (η : X) ∈ D.sheaf.nonvanishingLocus s) :
    X.ord (nativeCartierRationalRead k D s) (η : X) =
      -WeilDivisor.coeff D.toWeilDivisor η := by
  let _ : ∀ y : CodimensionOnePoint X,
      IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    fun y => IsNormalScheme.isDiscreteValuationRing_stalk (y : X) y.property
  let _ : SheafOfModules.isInvertible X D.sheaf := D.toInvertibleSheaf.property
  let U := D.sheaf.nonvanishingLocus s
  let _ : Nonempty U := ⟨⟨(η : X),hs⟩⟩
  let W := D.toWeilDivisor
  let f := nativeCartierRationalRead k D s
  obtain ⟨r,hr⟩ := exists_orderAt_eq η (-WeilDivisor.coeff W η)
  let v : X.functionFieldˣ := Additive.toMul r
  have hOrd : X.ord (v : X.functionField) (η : X) = -WeilDivisor.coeff W η :=
    (orderAt_apply η r).symm.trans hr
  let a := (Scheme.rationalFunctionsEquiv U).symm (v : X.functionField)
  have ha : Scheme.rationalFunctionsEquiv U a = (v : X.functionField) :=
    (Scheme.rationalFunctionsEquiv U).apply_symm_apply _
  have hVal : X.ord (Scheme.rationalFunctionsEquiv U a) (η : X) = -WeilDivisor.coeff W η :=
    (congrArg (fun z : X.functionField => X.ord z (η : X)) ha).trans hOrd
  obtain ⟨V,i,hηV,hV⟩ :=
    (exists_map_mem_sections_iff_codimensionOne W η hs a).mpr (Or.inr hVal.ge)
  let _ : Nonempty V := ⟨⟨(η : X),hηV⟩⟩
  let tR := (Scheme.rationalFunctions X).presheaf.map i.op a
  have htR : tR ∈ D.sections V := by
    rw [D.actual_sections_eq_toWeilDivisor_normal V]
    exact hV
  let t : Γ(D.sheaf,V) := Scheme.CartierDivisor.sectionMk tR htR
  have ht : Scheme.Modules.Hom.app D.sheafι V t = tR :=
    Scheme.CartierDivisor.sheafι_app_sectionMk tR htR
  let sV : Γ(D.sheaf,V) := D.sheaf.presheaf.map V.leTop.op s
  have hGen : V ≤ D.sheaf.nonvanishingLocus sV := by
    change V ≤ D.sheaf.nonvanishingLocus (D.sheaf.presheaf.map V.leTop.op s)
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl i.le
  obtain ⟨q,hq⟩ :=
    surjective_smul_of_le_nonvanishingLocus (M:=D.sheaf) hGen t
  let F := Scheme.Modules.Hom.appₗ D.sheafι V
  let e := Scheme.rationalFunctionsEquiv V
  have hSRead : e (F sV) = f :=
    (actual_native_cartier_rational_read_restriction (k:=k) D V s).symm
  have hTRead : e (F t) = (v : X.functionField) := calc
    _ = e tR := congrArg e ht
    _ = Scheme.rationalFunctionsEquiv U a := Scheme.rationalFunctionsEquiv_map i a
    _ = _ := ha
  have hProd : (v : X.functionField) = X.germToFunctionField V q * f := calc
    _ = e (F t) := hTRead.symm
    _ = e (F (q • sV)) := congrArg (fun b : Γ(D.sheaf,V) => e (F b)) hq.symm
    _ = e (q • F sV) := congrArg e (F.map_smul q sV)
    _ = X.germToFunctionField V q * e (F sV) := by
      rw [e.map_smul,Algebra.smul_def,RingHom.algebraMap_toAlgebra]
    _ = _ := congrArg (fun b : X.functionField => X.germToFunctionField V q * b) hSRead
  have hqNZ : X.germToFunctionField V q ≠ 0 := by
    intro h0
    apply v.ne_zero
    rw [hProd,h0,zero_mul]
  have hfNZ : f ≠ 0 := by
    intro h0
    apply v.ne_zero
    rw [hProd,h0,mul_zero]
  have hMem : Scheme.Modules.Hom.app D.sheafι ⊤ s ∈ sections W ⊤ := by
    have hMemD := D.sheafι_app_mem ⊤ s
    rw [D.actual_sections_eq_toWeilDivisor_normal ⊤] at hMemD
    exact hMemD
  have hfRead : Scheme.rationalFunctionsEquiv (⊤ : X.Opens)
      (Scheme.Modules.Hom.app D.sheafι ⊤ s) = f :=
    (actual_native_cartier_rational_read_apply k D s).symm
  have hLower : -WeilDivisor.coeff W η ≤ X.ord f (η : X) := by
    have hl := ((mem_sections_iff.mp hMem).resolve_left
      (fun h0 => hfNZ (hfRead.symm.trans h0))) η trivial
    exact hl.trans_eq (congrArg (fun z : X.functionField => X.ord z (η : X)) hfRead)
  have hqOrd := TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_nonneg q hηV
  rw [hProd,Scheme.ord_mul hqNZ hfNZ] at hOrd
  change X.ord f (η : X) = -WeilDivisor.coeff W η
  omega

end
end EPI.NativeCartierGeneratingSectionOrder
