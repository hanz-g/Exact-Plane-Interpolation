import EPI.SeamParameterCover

/-! Every one of the original center charts carries the actual coordinate isomorphisms. -/
namespace EPI.Incidence.Coble.ParameterOpen
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open MvPolynomial Image EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.PlaneBlowup
variable {K A B : Type*} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
variable {z w : Fin 2 → K} {a : K}
variable {G : Piece K} {ρ : H 2 K →ₐ[K] A} {σ : Polynomial K →ₐ[K] A}

open EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet EPI.Incidence.Coble.NodeLocal
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {D : Expansion K 11}
variable {Q : Quartics (point e)} {s : PatchIndex} {i k : Fin 2} {p t : H 2 K}
variable {E : Expansion K 1}
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.FastContacts
variable {v₀ : Ten → Geometric K × Geometric K} {q f : Bridge.Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y f}
variable [CharZero K] [IsAlgClosed K]

structure LocalChart (e : FieldOfDefinition →+* K) (F : H 3 K) (s : PatchIndex)
    (D : Expansion K 11) (E : Expansion K 1) : Prop where
  equation : residualBase D = curve e F s
  bridges : BridgeProduct.Covered e D E (avoid e s)
  charts : ∀ Q : Quartics (point e), ∀ t, Avoids (avoid e s) t →
    Ideal.span {basicMap D t (NormalBase.diagonal Q s 0),
      basicMap D t (NormalBase.diagonal Q s 1)} = ⊤ ∧
    ∀ i, Nonempty (Identification (patch D Q s t i))

theorem local_chart (l : Equation (point e) F) (h : residualBase D = curve e F s)
    (b : BridgeProduct.Covered e D E (avoid e s)) : LocalChart e F s D E :=
  ⟨h,b,fun Q _ w => ⟨cover Q l h w,local_iso Q l h w b.regular⟩⟩

structure Atlas (V : LocalDisk.Cover Y f) : Prop where
  plane : ∀ r, LocalChart e V.equation (.plain r) (swift V r) (gentle V r)
  first : ∀ i, LocalChart e V.equation (.over 0 i) (Y.first i) (V.slow.first i)
  old : ∀ r i, LocalChart e V.equation (.over (indexOf r) i)
    (Y.old r i) (V.slow.old r i)

theorem atlas (b : BridgeProduct.Products V) : Atlas V := by
  refine ⟨fun r => local_chart V.sextic (base_eq V r) (b.plane r),fun i => ?_,
    fun r i => local_chart V.sextic (V.centers.old_base r i) (b.old r i)⟩
  refine local_chart V.sextic ?_ (b.first i)
  rw [curve,first_site]
  exact V.centers.first_base i
end
end EPI.Incidence.Coble.ParameterOpen
