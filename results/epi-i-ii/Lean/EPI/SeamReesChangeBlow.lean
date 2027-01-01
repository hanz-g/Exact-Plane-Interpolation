import EPI.SeamReesChangePull

/-! Move the center of the plane blowup over the original power-series ring and recover both fibers. -/
namespace EPI.Incidence.Coble.ReesChange
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {i : Fin 2} {p : K × K} {z : Fin 2 → K}
variable {w : Fin 2 → PowerSeries K} {p' : Geometric K × Geometric K}
variable {S T : Expansion K m} {q : Bin (Geometric K)} {f : Bin K}

def radial (w : Fin 2 → A) (i : Fin 2) : Bin A →+* Bin A :=
  (polarMap i).comp (Smoothing.atPoint w)

theorem radial_C (w : Fin 2 → A) (i : Fin 2) (a : A) : radial w i (C a) = C a := by
  rw [radial,RingHom.comp_apply,atPoint_C,polarMap_C]

theorem radial_X (w : Fin 2 → A) (i k : Fin 2) :
    radial w i (X k) = X 0 * ray i (X 1) k + C (w k) := by
  rw [radial,RingHom.comp_apply,atPoint_X,map_add,polarMap_C,polarMap_X]

theorem radial_field (ρ : A →+* K) {w : Fin 2 → A} (r : ρ ∘ w = markCoordinate p)
    (i : Fin 2) (F : Bin A) :
    MvPolynomial.map ρ (radial w i F) = blow p i (MvPolynomial.map ρ F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [radial_C,map_C,blow_C]
  | add F G s t => rw [map_add,map_add,s,t,map_add,map_add]
  | mul_X F k s =>
    rw [map_mul,map_mul,s,map_mul,map_X,map_mul,radial_X,blow_X,map_add,map_mul,map_X,map_C,
      show ρ (w k) = markCoordinate p k from congrFun r k]
    by_cases e : k = i <;> simp [PlaneBlowup.ray,e]

def ArcPoint (w : Fin 2 → PowerSeries K) (p : K × K) (p' : Geometric K × Geometric K) :=
  PowerSeries.constantCoeff ∘ w = markCoordinate p ∧ genericMap K ∘ w = markCoordinate p'

theorem arc_point (t : At (standard K) (markCoordinate p) (markCoordinate p')) :
    ∃! w, ArcPoint w p p' := by
  choose w l r using t
  refine ⟨w,⟨funext l,funext r⟩,fun y h => ?_⟩
  funext i
  exact generic_inj K ((congrFun h.2 i).trans (r i).symm)

end
end EPI.Incidence.Coble.ReesChange
