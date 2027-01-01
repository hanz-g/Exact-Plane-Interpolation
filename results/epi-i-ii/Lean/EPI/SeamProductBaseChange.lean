import EPI.SeamProductCross

/-! Coordinate descriptions commute with arbitrary base changes. -/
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

def fastBase (p : SplitSections.Separates U r S T) (d : Distinct r) (σ : A →+* B) :
    FastRing U S →+* FastRing (U.map σ) (MvPolynomial.map σ S) :=
  (fastEquiv (p.map σ) (distinct_map d σ)).symm.toRingEquiv.toRingHom.comp
    ((RingHom.pi fun i => σ.comp (Pi.evalRingHom _ i)).comp (fastEquiv p d).toRingEquiv.toRingHom)

def slowBase (p : SplitSections.Separates U r S T) (σ : A →+* B) :
    SlowRing U T →+* SlowRing (U.map σ) (MvPolynomial.map σ T) :=
  (slowEquiv (p.map σ)).symm.toRingEquiv.toRingHom.comp
    (σ.comp (slowEquiv p).toRingEquiv.toRingHom)

theorem fast_natural (σ : A →+* B) (x : FastRing U S) :
    fastEquiv (p.map σ) (distinct_map d σ) (fastBase p d σ x) = σ ∘ fastEquiv p d x :=
  (fastEquiv (p.map σ) (distinct_map d σ)).apply_symm_apply _

theorem slow_natural (σ : A →+* B) (x : SlowRing U T) :
    slowEquiv (p.map σ) (slowBase p σ x) = σ (slowEquiv p x) :=
  (slowEquiv (p.map σ)).apply_symm_apply _

theorem fastBase_apply (σ : A →+* B) (P : Polynomial A) :
    fastBase p d σ (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ (P.map σ) := by
  apply (fastEquiv (p.map σ) (distinct_map d σ)).injective
  rw [fast_natural]
  funext i
  rw [Function.comp_apply,fast_apply,fast_apply,Function.comp_apply,eval_map,eval₂_at_apply]

theorem slowBase_apply (σ : A →+* B) (P : Polynomial A) :
    slowBase p σ (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ (P.map σ) := by
  apply (slowEquiv (p.map σ)).injective
  rw [slow_natural,slow_apply,slow_apply,eval_map,← σ.map_zero,eval₂_at_apply]

theorem cross_base (σ : A →+* B) (x : FastRing U S) :
    cross (p.map σ) (q.map σ) (distinct_map d σ) (fastBase p d σ x) =
      fastBase q d σ (cross p q d x) := by
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [cross_apply,fastBase_apply,fastBase_apply,cross_apply]

theorem poleCross_base (σ : A →+* B) (x : SlowRing U T) :
    poleCross (p.map σ) (q.map σ) (slowBase p σ x) =
      slowBase q σ (poleCross p q x) := by
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [poleCross_apply,slowBase_apply,slowBase_apply,poleCross_apply]
end
end EPI.Incidence.Coble.BridgeProduct
