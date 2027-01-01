import EPI.SeamProductOrbitMap

/-! Evaluation on homogeneous points is contravariant on the ring and natural in the base. -/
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

variable {W : Matrix2 A} {S' T' S'' T'' : Bin A}
variable (p : SplitSections.Separates U r S T) (q : SplitSections.Separates V r S' T')
variable (l : SplitSections.Separates W r S'' T'') (d : Distinct r)

variable (g : Tests U r S T)
variable (h : Tests (U.map σ) (σ ∘ r) (MvPolynomial.map σ S) (MvPolynomial.map σ T))

theorem fastPoints_map (w : Orbit S) (z : FastRing U S) :
    fastPoints (p.map σ) h (orbitMap σ w) (fastBase p d σ z) = σ (fastPoints p g w z) := by
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [fastBase_apply,fastPoints_apply,fastPoints_apply,ratio_map g,eval_map]
  rw [show (rootMap σ (classify g w)).1 = σ (classify g w).1 from rfl,eval₂_at_apply]

theorem slowPoints_map (w : Orbit T) (z : SlowRing U T) :
    slowPoints (p.map σ) h (orbitMap σ w) (slowBase p σ z) = σ (slowPoints p g w z) := by
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [slowBase_apply,slowPoints_apply,slowPoints_apply,eval_map,← σ.map_zero,eval₂_at_apply]

theorem orbit_compatible (s : Tests V r S' T')
    (t : Tests (V.map σ) (σ ∘ r) (MvPolynomial.map σ S') (MvPolynomial.map σ T')) (w : Orbit S) :
    transit h t (orbitMap σ w) = orbitMap σ (transit g s w) := by
  apply (classify t).injective
  rw [ratio_map s t,transit,transit,Equiv.trans_apply,Equiv.trans_apply,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,ratio_map g h]
end
end EPI.Incidence.Coble.BridgeProduct
