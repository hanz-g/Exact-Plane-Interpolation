import EPI.SeamNodeLocalTotal

/-! Any two infinitesimal coordinates at a seam contact specify a unique point on the total curve, including its map from the parameter ring. -/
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

variable {n : ℕ} {σ ψ : PowerSeries K →+* A} {h : A}

variable {m : ℕ} {J : Bin (PowerSeries K)} {D : Fin (m+1) → Bin (PowerSeries K)}

set_option maxHeartbeats 740000

theorem total_injective (l : Thick ρ al) (t : AtContact PowerSeries.constantCoeff z J D) :
    Function.Injective (totalCoordinates (ρ:=ρ) (al:=al) (z:=z) (J:=J) (D:=D)) := by
  rintro ⟨⟨σ,x,v⟩,s,k,p⟩ ⟨⟨ψ,y,w⟩,a,b,q⟩ e
  have r : (eval x (MvPolynomial.map σ J),v) = (eval y (MvPolynomial.map ψ J),w) :=
    e
  obtain ⟨d,rfl⟩ := Prod.mk.inj r
  have c : σ PowerSeries.X = ψ PowerSeries.X :=
    p.2.2.1.symm.trans ((congrArg (· * v) d).trans q.2.2.1)
  have i : σ = ψ := determined (s.trans a.symm) c
    (nil_value l ((DFunLike.congr_fun k _).trans PowerSeries.constantCoeff_X))
  subst ψ
  have j := contact_map (σ:=σ) (τ:=ρ) k t
  have u := eliminate l j ((map_value q.1 _).trans j.on_base) p.2.1
  have h : x = y := u.unique ⟨p.1,d,p.2.2.2⟩ ⟨q.1,rfl,q.2.2.2⟩
  subst y
  rfl

theorem total_onto (l : Thick ρ al) (t : AtContact PowerSeries.constantCoeff z J D)
    (a : ρ h = 0) (b : ρ c = 0) :
    ∃ p : Total ρ al z J D, totalCoordinates p = (h,c) := by
  have r : ρ (h*c) = 0 := by rw [map_mul,a,zero_mul]
  obtain ⟨σ,⟨s,k⟩,_⟩ := base_exists l r
  have q := based l s ((congrArg ρ k).trans r)
  have j := contact_map (σ:=σ) (τ:=ρ) q t
  obtain ⟨x,⟨m,u,v⟩,_⟩ := eliminate l j a b
  refine ⟨⟨(σ,x,c),s,q,m,b,?_,v⟩,Prod.ext u rfl⟩
  exact (congrArg (· * c) u).trans k.symm

end
end EPI.Incidence.Coble.NodeLocal
