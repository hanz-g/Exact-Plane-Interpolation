import EPIEllipticTateLineTaylorProducts

/-! Couple each quasi-periodic function to its actual Taylor series at the marked point. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

open PowerSeries

variable [CharZero K] {s : ℤ}

open Finset


def direct (hq : ‖(q : K)‖ < 1) (p : Kˣ) (s : ℤ) :
    Homogeneous.System Kˣ ((Kˣ → K) × PowerSeries K) where
  has b d v := ∃ (hd : 0 < d) (f : Space q b d),
    (∀ u, value hq hd u f = v.1 u) ∧ taylor s p f.val = v.2
  zero _ _ h := ⟨h,0,fun _ => map_zero _,taylor_zero _ _⟩
  add := by
    rintro _ _ _ _ ⟨hd,f,hf,ef⟩ ⟨_,g,hg,eg⟩
    exact ⟨hd,f+g,fun u => by rw [map_add,hf,hg];rfl,
      (taylor_add (hq:=hq) hd f g p s).trans (by rw [ef,eg];rfl)⟩
  neg := by
    rintro _ _ _ ⟨hd,f,hf,ef⟩
    exact ⟨hd,-f,fun u => by rw [map_neg,hf];rfl,
      (taylor_neg f.val p s).trans (by rw [ef];rfl)⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨hd,f,hf,ef⟩ ⟨he,g,hg,eg⟩
    exact ⟨by omega,product f g,fun u => (value_product hq hd he f g u).trans
      (by rw [hf,hg];rfl),(taylor_product (hq:=hq) hd he f g p s).trans (by rw [ef,eg];rfl)⟩

def canonical (hq : ‖(q : K)‖ < 1) (p : Kˣ) (s : ℤ) : Disc hq p where
  sys := direct hq p s
  toRep := by
    rintro _ _ _ _ ⟨hd,f,hf,_⟩
    exact ⟨hd,f,hf⟩
  exists_germ := by
    rintro _ _ _ ⟨hd,f,hf⟩
    exact ⟨_,hd,f,hf,rfl⟩
  unique := by
    rintro b d H U V ⟨hd,f,hf,ef⟩ ⟨_,g,hg,eg⟩
    have w : f = g := unique hq hd ∅ (fun u _ => (hf u).trans (hg u).symm)
    subst g
    exact ef.symm.trans eg
  value := by
    rintro _ _ _ _ ⟨hd,f,hf,ef⟩
    exact (congrArg constantCoeff ef.symm).trans ((constant_taylor hq hd f p s).trans (hf p))

theorem canonical_has (hq : ‖(q : K)‖ < 1) (hd : 0 < d) (f : Space q b d)
    (p : Kˣ) (s : ℤ) :
    (canonical hq p s).sys.has b d (fun u => value hq hd u f,taylor s p f.val) :=
  ⟨hd,f,fun _ => rfl,rfl⟩

end
end EPI.Elliptic.TateLine
