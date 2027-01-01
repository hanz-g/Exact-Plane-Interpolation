import EPI.TransverseSlow

/-! The infinitesimal target is the quotient by changes of the equation. The kernel consists exactly of motions admitting a lift of the specified section. -/
namespace EPI.Incidence.Coble.Transverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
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
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {X₀ z : Input → K} {dx : Motion K} {w₀ : Ten → D K × D K}
variable {s' : Data (D K)} {Y : Output → K}
variable {Q : Bin A} {W G : Levels → Bin A}
variable {D₀ : Ten → Bin A}
open Deform
variable {p' : Bin (D K)}
variable {v₁ : Ten → K × K} {v' v₁' : Ten → L × L}
variable {q' j' : R L} {α : K} {dx' : Motion K}

variable {B₀ : LocalData K}

def differential (v : Ten → K × K) (a : Div) (f : R K) : Motion K →ₗ[K] Coker v a :=
  (Normal.obstruction v a).comp (velocityData f)

theorem differential_zero :
    differential v a f dx = 0 ↔ Normal.Lift v a f dx := lift_iff.symm

theorem jet_equiv {p q : LocalData K} :
    localJets v a p = localJets v a q ↔
      ∀ i, p i - q i ∈ markedIdeal (v i) ^ ordersOf a i := by
  refine ⟨fun t i => ?_,jets_same⟩
  have y := congrArg (fun x => x) t
  rw [← sub_eq_zero,← map_sub] at y
  rw [marked_iff]
  intro c d l
  obtain ⟨k,e⟩ := slot_exists (n:=ordersOf a i) (d:=EPI.PolynomialJet.index c d)
    (by rwa [index_degree])
  rw [← e]
  exact congrFun y ⟨i,k⟩

theorem differential_iff :
    differential v a f dx = Normal.obstruction v a B₀ ↔
      Realize v a f dx (localJets v a B₀) := by
  change Normal.obstruction v a (velocityData f dx) = _ ↔ _
  rw [eq_comm,← sub_eq_zero,← map_sub,obstruct_iff]
  unfold Fill Realize
  apply exists_congr
  intro r
  rw [mem_restrictTotalDegree,changeTest,jet_equiv]
  simp only [Normal.derivative,Pi.sub_apply,show ∀ i, velocityData f dx i = direction (dx i) f
    from fun _ => rfl]
  simp only [sub_sub_eq_add_sub]

theorem Realize.obstruct {y : Values K a} (k : Realize v a f dx y) :
    differential v a f dx = (LinearMap.range (Normal.matrix v a).mulVecLin).mkQ y := by
  obtain ⟨u,rfl⟩ := local_onto v a y
  exact differential_iff.mpr k

end
end EPI.Incidence.Coble.Transverse
