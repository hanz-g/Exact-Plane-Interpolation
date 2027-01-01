import EPI.SmoothSextic

/-! Surjectivity of the entire 8544-row old block, keeping the external displacement off. Each of the eleven old layers is corrected after moving the marks. -/
namespace EPI.Incidence.Coble.Smoothing
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}

variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}


variable {b c : Data A} {s : Data K} {t : Data L}


open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {z : Input → K} {dx : Motion K}

variable {j' : R L} {v' : Ten → L × L} {u' : Fin 2 → L} {w' : Levels → R L}
variable {dy : Levels → R K}


variable {dj : R K} {dw dg : Levels → R K} {a : Div}


theorem assign_global [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (u : Fin 2 → K) (w g : Levels → R K) (y : Old → K) :
    ∃ dx dj dw, Permitted dx dj dw 0 ∧
      changes (base (point e) (affine F) u w g) dx dj dw = y := by
  obtain ⟨p,a,h,t,b⟩ := prescribe_sextic e l (y ∘ Sum.inl)
  have q (i : Fin 11) : ∃ c : R K, c.totalDegree ≤ 6*(i.val+1)+1 ∧
      changeTest (site (point e)) (Seam.layer (i.val+1) 0) (w i.succ) c a =
        fun k => y (.inr ⟨i,k⟩) := by
    obtain ⟨c,r,z⟩ := prescribe_full (Seam.full e (i.val+1)) (w i.succ) a
      (fun k => y (.inr ⟨i,k⟩))
    exact ⟨c,by simpa only [Seam.layer,systemClass,Int.toNat_natCast] using r,z⟩
  choose c r z using q
  let d : Levels → R K := Fin.cases 0 c
  refine ⟨a,p,d,⟨t,by omega,⟨0,by simp [d]⟩,fun i => ?_,fun _ => Or.inl rfl⟩,?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [d]
    simpa [d] using r i
  funext i
  rcases i with i|⟨i,k⟩
  · exact congrFun b i
  change changeTest (site (point e)) _ (w i.succ) (d i.succ) a k = _
  rw [show d i.succ = c i by simp [d]]
  exact congrFun (z i) k

theorem horizontal_onto [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (b : Center (point e) (affine F) u w g) :
    Function.Surjective (horizontal (base (point e) (affine F) u w g)) := by
  intro y
  obtain ⟨dx,dj,dw,t,k⟩ := assign_global e l u w g y
  obtain ⟨z,q⟩ := t.tangent (generic_inj K) b
  exact ⟨z,(old_derivative _ q).trans k⟩

end
end EPI.Incidence.Coble.Smoothing
