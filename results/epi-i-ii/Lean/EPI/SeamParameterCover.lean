import EPI.SeamParameterPatch

/-! Two principal opens cover the actual center ring and are isomorphic to opens on the parameter line. -/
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
variable [CharZero K] [IsAlgClosed K]

theorem cover (Q : Quartics (point e)) (l : Equation (point e) F)
    (h : residualBase D = curve e F s) (v : Avoids (avoid e s) t) :
    Ideal.span {basicMap D t (NormalBase.diagonal Q s 0),
      basicMap D t (NormalBase.diagonal Q s 1)} = ⊤ := by
  apply point_span (K:=K)
  intro ψ
  obtain ⟨z,m,a,b⟩ := basic_point ψ
  rw [h] at a
  obtain ⟨i,k⟩ := two_opens Q l (fun q => b (v z q)) a
  refine ⟨basicMap D t (NormalBase.diagonal Q s i),?_,?_⟩
  · apply Ideal.subset_span
    fin_cases i <;> simp
  exact fun g => k (by rw [← m];exact g)

theorem local_iso (Q : Quartics (point e)) (l : Equation (point e) F)
    (h : residualBase D = curve e F s) (v : Avoids (avoid e s) t)
    (a : SplitSections.Basis e D E (avoid e s)) (i : Fin 2) :
    Nonempty (Identification (patch D Q s t i)) := by
  have : IsReduced (PlaneRing (patch D Q s t i)) := a.reduced
  exact identify (patch_graph l h v Q i)

theorem explicit_iso (Q : Quartics (point e)) (l : Equation (point e) F)
    (h : residualBase D = curve e F s) (v : Avoids (avoid e s) t)
    (a : SplitSections.Basis e D E (avoid e s)) (i : Fin 2) :
    Nonempty (Basic D (t * NormalBase.diagonal Q s i) ≃ₐ[K] Param (patch D Q s t i)) := by
  obtain ⟨u⟩ := local_iso Q l h v a i
  exact ⟨u.iso⟩
end
end EPI.Incidence.Coble.ParameterOpen
