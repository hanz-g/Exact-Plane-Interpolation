import EPIPaperICommonSymmetricOneTopCoefficient
import EPIPaperICommonLineReadLinear

/-! A single linear map compares the highest binary coefficient with the marked residual section -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

open EPI.ActualNormalConnecting
variable {K : Type u} [Field K] [X.Over (Spec (CommRingCat.of K))]
variable {N : X.Modules} (C : Realized K N)
attribute [local instance] overClosed
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal FastCurve EPIOneMarkedRees EPI.PolynomialJet
open EPIShared.ActualAtSitesMatrix BiranII Bridge Smoothing Seam MarkedSlice
open CentralJets PlaneBlowup
attribute [local instance] row_coherent
variable {v : Ten → K × K} {f s : Bin K} {D A : Div}
variable {Y : Actual v A f} {σ : TestRow A → K} {q p a c : ℕ}
variable {J : X.IdealSheafData} {L : InvertibleSheaf X} {R : C.rows}

variable (E : OnDivisor C R J L Y D s σ)
  (e : LineFrame ((Scheme.Modules.pullback C.ideal.subschemeι).obj T) E.ref.domain)


variable (H : Submodule K Γ((Scheme.Modules.pullback C.ideal.subschemeι).obj T,⊤))

attribute [local instance] openAlgebra


def lastRead (q p a c : ℕ) : Wspace C R J L q p a c a →ₗ[K] Γ(C.ideal.subscheme,E.ref.domain) where
  toFun := fun w => coords E.ref.affine E.ref.pair E.ref.twist w.val (Fin.last a)
  map_add' := by
    intro x y
    simp only [Submodule.coe_add,coords,map_add,Pi.add_apply]
  map_smul' := by
    intro r w
    change coords _ _ _ (baseRingToGlobalSections K C.ideal.subscheme r • w.val) (Fin.last a) =
      C.ideal.subscheme.presheaf.map E.ref.domain.leTop.op
        (baseRingToGlobalSections K C.ideal.subscheme r) * coords _ _ _ w.val (Fin.last a)
    rw [coords_smul,Pi.smul_apply,smul_eq_mul]

def joinedMap (q p a c : ℕ) :
    (Wspace C R J L q p a c a × H) →ₗ[K] Γ(C.ideal.subscheme,E.ref.domain) :=
  (lastRead C E q p a c).coprod (-((readScaled K e (E.φ (res f s)^c)).domRestrict H))

theorem injective_iff_joined :
    Function.Injective (joinedMap C E e H q p a c) ↔ Joined C E e H q p a c := by
  rw [injective_iff_map_eq_zero]
  have z (w : Wspace C R J L q p a c a) (u : H) :
      joinedMap C E e H q p a c (w,u) = 0 ↔
      coords E.ref.affine E.ref.pair E.ref.twist w.val (Fin.last a) =
        E.φ (res f s)^c * e.read u.val := by
    change _ + -_ = (0 : Γ(C.ideal.subscheme,E.ref.domain)) ↔ _
    rw [← sub_eq_add_neg,sub_eq_zero]
    rfl
  constructor
  · intro h w b d
    exact Prod.mk.inj (h (w,b) ((z w b).mpr d))
  rintro h ⟨w,b⟩ d
  obtain ⟨rfl,rfl⟩ := h w b ((z w b).mp d)
  rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
