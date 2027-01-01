import EPI.SeamSpliceInf

/-! The two pieces in the old affine face meet scheme-theoretically in the base equations J and the leading row. -/
namespace EPI.Incidence.Coble.Splice
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

variable {I J : Ideal A}
variable {F G D : Bin K} {S T : Expansion K m} {z : Fin 2 → K}

open Polynomial

theorem ratio_special (A : Type*) [CommRing A] [IsDomain A] :
    Specialization (Polynomial.constantCoeff (R:=A)) X where
  onto a := ⟨C a,coeff_C_zero⟩
  exact _ := X_dvd_iff.symm
  param _ t := (mul_eq_zero.mp t).resolve_left X_ne_zero

def oldForm (S : Expansion K m) := chartForm .old (residualRows S)
def normalPiece (S : Expansion K m) := pairIdeal (C (residualBase S)) (oldForm S)
def oldPiece (S : Expansion K m) := pairIdeal X (oldForm S)
def seamIdeal (S : Expansion K m) := pairIdeal (residualBase S) (residualRows S 0)
def meeting (S : Expansion K m) := normalPiece S ⊔ oldPiece S

theorem zero_form (S : Expansion K m) :
    Polynomial.constantCoeff (oldForm S) = residualRows S 0 := chart_coeff .old _ 0

theorem zero_plane (a : A) : Polynomial.constantCoeff (C a) = a := coeff_C_zero

theorem Separate.intersection (l : Separate S) :
    pairIdeal (equationAtZero S .old) (chartForm .old (residualRows S)) =
      normalPiece S ⊓ oldPiece S := by
  apply pair_inf (ratio_special _)
  rw [zero_plane,show chartForm .old (residualRows S) = oldForm S from rfl,zero_form]
  exact l.coprime

theorem component_intersection (S : Expansion K m) (x : Polynomial (Bin K)) :
    x ∈ meeting S ↔ Polynomial.constantCoeff x ∈ seamIdeal S := by
  have k := ratio_special (Bin K)
  rw [meeting,Submodule.mem_sup]
  constructor
  · rintro ⟨a,u,b,v,rfl⟩
    obtain ⟨r,t,rfl⟩ := Ideal.mem_span_pair.mp u
    rw [oldPiece,pair_modulo k,zero_form] at v
    obtain ⟨q,h⟩ := v
    rw [map_add,map_add,map_mul,map_mul,zero_plane,zero_form,h]
    exact Ideal.mem_span_pair.mpr ⟨Polynomial.constantCoeff r,Polynomial.constantCoeff t+q,by ring⟩
  intro w
  obtain ⟨r,t,e⟩ := Ideal.mem_span_pair.mp w
  let a := C r * C (residualBase S)
  refine ⟨a,Ideal.mem_span_pair.mpr ⟨C r,0,by rw [zero_mul,add_zero]⟩,
    x-a,?_,by abel⟩
  rw [oldPiece,pair_modulo k,zero_form]
  refine ⟨t,?_⟩
  dsimp only [a]
  rw [map_sub,map_mul,zero_plane,zero_plane,← e]
  ring
end
end EPI.Incidence.Coble.Splice
