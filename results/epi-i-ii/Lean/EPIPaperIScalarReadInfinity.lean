import EPIPaperIScalarEquationOnTrait
import EPIEllipticMarkedCubicInfinityTest

/-! A homogeneous trait read determines the marked point and its old label together. The vanishing denominator case gives infinity with no further section computation. -/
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
open scoped LaurentSeries
variable {F : Type*} [Field F] [Algebra (LaurentSeries F) K]
variable {R : Type*} [CommRing R] {δ : Fin 6 → PowerSeries F}
  {b : RawContacts δ R} (ruling : OldRuling b)
variable {Z U V : PowerSeries F} {z : F}
local notation "ι" => includePS F
local notation "ψ" => algebraMap (LaurentSeries F) K

def genericScalars (F K : Type*) [Field F] [Field K] [Algebra (LaurentSeries F) K] :
    PowerSeries F →+* K := (algebraMap (LaurentSeries F) K).comp (includePS F)

theorem genericScalars_injective : Function.Injective (genericScalars F K) :=
  (ψ).injective.comp (show Function.Injective ι from IsFractionRing.injective _ _)

local notation "β" => genericScalars F K

theorem read_marked (l : IsUnit (δ 5)) (a : z ≠ 0) (h : raw δ Z U V = 0)
    (k : ruling.Specializes z Z U V) :
    ∃ n : Mark K, MarkValues n (β Z) (β U) (β V) ∧ ruling.Marked z n := by
  by_cases t : Z = 0
  · subst Z
    have u := at_zero_denominator l.ne_zero h
    obtain ⟨_,v,j⟩ := ruling.infinity_test l a h k (map_zero _)
    have g : V ≠ 0 := fun e => v (by rw [e,map_zero])
    exact ⟨none,⟨map_zero _,u ▸ map_zero _,(map_ne_zero_iff β genericScalars_injective).mpr g⟩,j⟩
  · have e := (map_ne_zero_iff β genericScalars_injective).mpr t
    refine ⟨some (β U / β Z, β V / β Z),⟨e,?_,?_⟩,Z,U,V,t,h,?_,?_,k⟩ <;>
      exact (div_mul_cancel₀ _ e).symm

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
