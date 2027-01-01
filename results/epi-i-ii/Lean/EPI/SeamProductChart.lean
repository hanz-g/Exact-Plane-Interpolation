import EPI.SeamProductRatio

/-! Dehomogenize the original transformed fast and slow equations on the charts proved to contain every primitive solution. -/
namespace EPI.Incidence.Coble.BridgeProduct
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.ProjectiveRows
open Polynomial Bridge
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K] {e : FieldOfDefinition →+* K}
variable {ι : Type*} [Fintype ι] {f : ι → A} {i j : ι} {σ : A →+* B}

variable {U V : Matrix2 A} {S T : Bin A} {r : Fin 11 → A}
variable {a b c d u v x y : A}

def fastChart (U : Matrix2 A) (S : Bin A) :=
  MvPolynomial.eval₂Hom C ![1,X] (inverse U S)

def slowChart (U : Matrix2 A) (T : Bin A) :=
  MvPolynomial.eval₂Hom C ![X,1] (inverse U T)

theorem fast_chart (h : SplitSections.Separates U r S T) :
    fastChart U S = C (atPole U S) * nodes r univ := by
  rw [fastChart,h.fast]
  simp only [SplitSections.binary,nodes,map_mul,MvPolynomial.eval₂Hom_C,map_prod,map_sub,
    MvPolynomial.eval₂Hom_X',cons_val_one,cons_val_zero,mul_one]

theorem slow_chart (h : SplitSections.Separates U r S T) :
    slowChart U T = C (atZero U T) * X := by
  rw [slowChart,h.slow,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X']
  rfl

theorem fast_ideal (h : SplitSections.Separates U r S T) :
    Ideal.span {fastChart U S} = Ideal.span {nodes r univ} := by
  rw [fast_chart h,Ideal.span_singleton_mul_left_unit (h.pole_unit.map _)]

theorem slow_ideal (h : SplitSections.Separates U r S T) :
    Ideal.span {slowChart U T} = Ideal.span {X} := by
  rw [slow_chart h,Ideal.span_singleton_mul_left_unit (h.zero_unit.map _)]
end
end EPI.Incidence.Coble.BridgeProduct
