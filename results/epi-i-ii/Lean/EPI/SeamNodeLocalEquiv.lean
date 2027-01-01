import EPI.SeamNodeLocalModel

/-! Projection identifies the completed curve in the seam chart with uv=h. The two factors are the pullback of the sextic equation and the chart ratio. -/
namespace EPI.Incidence.Coble.NodeLocal
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {m : ℕ} {J : Bin A} {D : Fin (m+1) → Bin A}
variable {h u v : A}

theorem projection_bijective (l : Thick ρ al) (t : AtContact ρ z J D) (h : A) :
    Function.Bijective (project (h:=h) t) := by
  constructor
  · rintro ⟨⟨x,v⟩,p⟩ ⟨⟨y,w⟩,q⟩ b
    have c : (eval x J,v) = (eval y J,w) := congrArg Subtype.val b
    obtain ⟨e,rfl⟩ := Prod.mk.inj c
    have a : ρ (eval y J) = 0 := (map_value q.1 J).trans t.on_base
    have u : x = y := (eliminate l t a p.2.1).unique
      ⟨p.1,e,p.2.2.2⟩ ⟨q.1,rfl,q.2.2.2⟩
    subst x
    rfl
  · rintro ⟨⟨u,v⟩,a,b,r⟩
    obtain ⟨x,⟨w,g,k⟩,_⟩ := eliminate l t a b
    refine ⟨⟨(x,v),w,b,?_,k⟩,Subtype.ext (Prod.ext g rfl)⟩
    exact (congrArg (· * v) g).trans r

def equivalence (l : Thick ρ al) (t : AtContact ρ z J D) (h : A) :
    Points ρ z J D h ≃ Node ρ h :=
  Equiv.ofBijective _ (projection_bijective l t h)

theorem over_zero (p : SeamPoint ρ z J D h x v) :
    eval x (atPair J (C h) (Seam.polynomial D)) = 0 := by
  rw [seam_factor D x p.2.2.1,p.2.2.2,mul_zero]

end
end EPI.Incidence.Coble.NodeLocal
