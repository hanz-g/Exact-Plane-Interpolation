import EPI.SeamSpliceResult
import TauCeti.RingTheory.Ideal.AffineBlowup.Basic

/-! Maps out of the actual two-generator blow-up chart are exactly the compatible maps into rings with regular denominator. -/
namespace EPI.Incidence.Coble.ModifiedChart
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open Polynomial
variable {K : Type*} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A B : Type*} [CommRing A] [CommRing B] {x y : A}

abbrev Native (I : Ideal A) (x : A) :=
  ↥(I.affineBlowup x (Localization.Away x))

abbrev coeff (I : Ideal A) (x : A) : A →+* Native I x :=
  algebraMap _ _

theorem native_reg (I : Ideal A) (x : A) : IsLeftRegular (coeff I x x) :=
  Ideal.isRegular_algebraMap_affineBlowup.left

theorem native_div {I : Ideal A} (hx : x ∈ I) (hy : y ∈ I) :
    coeff I x x ∣ coeff I x y := by
  rw [← Ideal.mem_span_singleton,coeff,← Ideal.map_algebraMap_affineBlowup hx]
  exact Ideal.mem_map_of_mem _ hy

theorem native_lift {I : Ideal A} {p : A →+* B}
    (d : IsLeftRegular (p x)) (t : Ideal.map p I ≤ Ideal.span {p x}) :
    OverMap (coeff I x) p := by
  let _ : Algebra A B := p.toAlgebra
  let f := Ideal.affineBlowupLift I x (Localization.Away x) (B:=B) t d
  refine ⟨f.toRingHom,RingHom.ext (fun r => f.commutes r),fun g e => ?_⟩
  let l : Native I x →ₐ[A] B := { g with commutes' := fun r => DFunLike.congr_fun e r }
  have h : l = f := Ideal.affineBlowup_algHom_ext d
  exact congrArg AlgHom.toRingHom h

theorem native_pair {I : Ideal A} {p : A →+* B} (e : pairIdeal x y = I)
    (d : IsLeftRegular (p x)) (l : p x ∣ p y) :
    OverMap (coeff I x) p := by
  apply native_lift d
  rw [← e,pairIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,Ideal.span_le]
  rintro _ (rfl|k)
  · exact Ideal.subset_span (Set.mem_singleton _)
  obtain rfl : _ = p y := k
  exact Ideal.mem_span_singleton.mpr l

end
end EPI.Incidence.Coble.ModifiedChart
