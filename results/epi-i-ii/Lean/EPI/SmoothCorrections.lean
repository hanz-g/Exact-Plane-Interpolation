import EPI.SmoothFixed

/-! The fixed-configuration map is contained in the image of the local differential restricted to the kernel of the old equations. -/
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


theorem permitted (x : Point K) (y : Fixed (site x)) :
    Permitted 0 0 (entries _ y) (inflate trims y.2.2) := by
  refine ⟨rfl,by simp,⟨y.1,entries_zero y⟩,fun i => ?_,short_inflate _⟩
  simpa only [Seam.layer,systemClass,Int.toNat_natCast] using
    (mem_sections.mp ((entries_free x y).layer_mem i)).1

theorem stationary (s : Data K) (h : ∀ i, dw i ∈ sections s.sites (Seam.layer i.val 0)) :
    changes s 0 0 dw = 0 := by
  funext i
  rcases i with i|⟨i,k⟩
  · change changeTest _ _ _ 0 0 _ = 0
    rw [still,map_zero,Pi.zero_apply]
  change changeTest _ _ _ (dw i.succ) 0 k = 0
  rw [still]
  have b := (jet_ideal (v:=s.sites) (a:=Seam.layer (i.val+1) 0) (dw i.succ)).mpr
    (mem_sections.mp (h i.succ)).2
  exact congrFun b k

theorem correction (b : Center x j u w g) (y : Fixed (site x)) :
    ∃ z, horizontal (base x j u w g) z = 0 ∧
      vertical (base x j u w g) z = fixedMap (site x) j (direction u j) y := by
  obtain ⟨z,q⟩ := (permitted x y).tangent (generic_inj K) b
  exact ⟨z,(old_derivative _ q).trans (stationary _ (entries_free x y).layer_mem),
    fixed_derivative _ q⟩

end
end EPI.Incidence.Coble.Smoothing
