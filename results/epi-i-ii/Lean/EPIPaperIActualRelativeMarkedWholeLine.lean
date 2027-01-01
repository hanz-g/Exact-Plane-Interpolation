import EPICoefficientsUpstairs
import EPI.SeamFiberEquationCompare
import EPIPaperICommonLatticeDegree

/-! The signed class line on a relative marked surface, before choosing
any second exceptional correction. Use the actual positive-minus-negative
representative of the original A lattice, now on the literal coefficient
family. Every actual marked Over square transports this line, including
the nonsplit coefficient extension to the geometric generic fibre. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.Hartogs EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.SectionCurve (Oplus total strictClass)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
variable {W : Ten → Fin 2 → R} {U : Ten → Fin 2 → S}

def actualRelativeMarkedPositiveLine (d : Separated W) (D : Div) :
    InvertibleSheaf (Surface W) :=
  InvertibleSheaf.tensorProduct
    ((InvertibleSheaf.pullback (down W)).obj (Oplus R 2 D.1.toNat))
    (ExceptionalWeight.cartier d (ordersOf D)).toInvertibleSheaf

def actualRelativeMarkedWholeLine (d : Separated W) (D : Div) :
    InvertibleSheaf (Surface W) :=
  (actualRelativeMarkedPositiveLine d D⁺).tensorProduct
    (actualRelativeMarkedPositiveLine d D⁻).dual

theorem actual_relative_positive_line_pullback_class
    (d : Separated W) (σ : R →+* S) (g : Surface U ⟶ Surface W)
    (h : FiberEquation.Over W σ U g) (D : Div) :
    LineBundleClass.pullback g (mk (actualRelativeMarkedPositiveLine d D)) =
      mk (actualRelativeMarkedPositiveLine h.apart D) := by
  let L := (InvertibleSheaf.pullback (down W)).obj (Oplus R 2 D.1.toNat)
  let L' := (InvertibleSheaf.pullback (down U)).obj (Oplus S 2 D.1.toNat)
  have hL : LineBundleClass.pullback g (mk L) = mk L' := by
    rw [LineBundleClass.pullback_mk,mk_eq_mk_iff]
    exact ⟨Hartogs.raisedIso σ g h.plane.w D.1.toNat⟩
  let I := ExceptionalWeight.weight W (ordersOf D)
  let I' := ExceptionalWeight.weight U (ordersOf D)
  let hI : I.IsEffectiveCartier := ExceptionalWeight.cartier d _
  let hI' : I'.IsEffectiveCartier := ExceptionalWeight.cartier h.apart _
  have he : I.comap g = I' :=
    ExceptionalWeight.weight_change σ g h.plane.w.symm h.marks _
  let hIC : (I.comap g).IsEffectiveCartier := he.symm ▸ hI'
  have hE : LineBundleClass.pullback g (mk hI.toInvertibleSheaf) =
      mk hI'.toInvertibleSheaf :=
    (hI.pullback_mk_toInvertibleSheaf (g:=g) hIC).trans
      (mk_toInvertibleSheaf_congr hIC hI' he)
  simp only [actualRelativeMarkedPositiveLine,mk_tensorProduct,LineBundleClass.pullback_mul]
  exact congrArg₂ (· * ·) hL hE

theorem actual_relative_whole_line_pullback_class
    (d : Separated W) (σ : R →+* S) (g : Surface U ⟶ Surface W)
    (h : FiberEquation.Over W σ U g) (D : Div) :
    LineBundleClass.pullback g (mk (actualRelativeMarkedWholeLine d D)) =
      mk (actualRelativeMarkedWholeLine h.apart D) := by
  simp only [actualRelativeMarkedWholeLine,mk_tensorProduct,← inv_mk,
    LineBundleClass.pullback_mul,LineBundleClass.pullback_inv]
  rw [actual_relative_positive_line_pullback_class d σ g h D⁺,
    actual_relative_positive_line_pullback_class d σ g h D⁻]

theorem actual_relative_whole_line_pullback_iso
    (d : Separated W) (σ : R →+* S) (g : Surface U ⟶ Surface W)
    (h : FiberEquation.Over W σ U g) (D : Div) :
    Nonempty (((Scheme.Modules.pullback g).obj (actualRelativeMarkedWholeLine d D).obj) ≅
      (actualRelativeMarkedWholeLine h.apart D).obj) := by
  have he := actual_relative_whole_line_pullback_class d σ g h D
  rw [LineBundleClass.pullback_mk,mk_eq_mk_iff] at he
  exact he

variable {K : Type u} [Field K] {v : Ten → K × K}
theorem actual_relative_whole_field_class (i : Function.Injective v)
    (d : Separated (coordsOf v)) (D : Div) :
    mk (actualRelativeMarkedWholeLine d D) = Lattice.signed i D := by
  simp only [actualRelativeMarkedWholeLine,actualRelativeMarkedPositiveLine,
    mk_tensorProduct,← inv_mk,Lattice.signed,div_eq_mul_inv]

theorem actual_relative_whole_field_iso (i : Function.Injective v)
    (d : Separated (coordsOf v)) (D : Div) :
    Nonempty ((actualRelativeMarkedWholeLine d D).obj ≅ (Lattice.whole i D).obj) :=
  mk_eq_mk_iff.mp ((actual_relative_whole_field_class i d D).trans
    (Lattice.whole_class i D).symm)

end
end EPI.Incidence.Coble.ActualSecondGeometry
