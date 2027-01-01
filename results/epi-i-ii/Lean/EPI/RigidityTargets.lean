import EPI.RigidityLast

/-! Insert a prescribed jet at each site, using only the last layer. The first jet is read after displacement. -/
namespace EPI.Incidence.Coble.Rigidity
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
variable {z z' : Cols → K}

variable {q₀ : LocalData K}

def endMap (K : Type*) [Field K] : R K →ₗ[K] (Levels → R K) where
  toFun := lastOnly
  map_add' a b := by
    funext i
    by_cases e : i = Fin.last 11
    · subst i
      simp [lastOnly]
    simp only [lastOnly,Pi.single_eq_of_ne e,Pi.add_apply,add_zero]
  map_smul' c a := by
    funext i
    by_cases e : i = Fin.last 11
    · subst i
      simp [lastOnly]
    simp only [lastOnly,Pi.single_eq_of_ne e,Pi.smul_apply,smul_zero]

def endpoints (i : Levels) : LocalData K →ₗ[K] LocalData K where
  toFun q j := endMap K (q j) i
  map_add' a b := by funext j;simp
  map_smul' c a := by funext j;simp

def leading (p : K × K) : LocalData K →ₗ[K] (Levels → R K) where
  toFun q := endMap K (shift p (q 0))
  map_add' a b := by simp
  map_smul' c a := by
    have t (p : K × K) (f : R K) : shift p (c • f) = c • shift p f := by
      rw [smul_eq_C_mul,smul_eq_C_mul,map_mul,shift_C]
    simp only [Pi.smul_apply,t,map_smul,RingHom.id_apply]

def request (v : Ten → K × K) (p : K × K) : LocalData K →ₗ[K] (Targets → K) where
  toFun q := Sum.elim (fun i =>
    localJets v (Seam.layer (i.1.val+1) 0) (endpoints i.1.succ q) i.2)
    (readRows Seam.sizes (leading p q))
  map_add' a b := by
    funext i
    rcases i with ⟨i,r⟩|r <;> simp
  map_smul' c a := by
    funext i
    rcases i with ⟨i,r⟩|r <;> simp

theorem request_old (t : operator s h₀ z = request s.sites p₀ q₀)
    {j : Ten} (l : j ≠ 0) (i : Levels) :
    stack z i - lastOnly (q₀ j) i ∈ markedIdeal (s.sites j) ^ (2*i.val-1) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  have m : jetMap s.sites (Seam.layer (i.val+1) 0) (stack z i.succ) =
      localJets s.sites (Seam.layer (i.val+1) 0) (endpoints i.succ q₀) := by
    funext r
    rw [← earlier s h₀ z i r,t]
    rfl
  have k := jets_at_iff.mp m j
  simp only [Seam.layer,systemClass,ordersOf,ite_eq_right l,Int.toNat_natCast] at k
  exact k

theorem request_near (t : operator s h₀ z = request s.sites p₀ q₀) (i : Levels) :
    (freeze s z).rows h₀ i - lastOnly (shift p₀ (q₀ 0)) i ∈
      markedIdeal (0,0) ^ (1+2*i.val) := by
  have e : readRows Seam.sizes ((freeze s z).rows h₀) =
      readRows Seam.sizes (leading p₀ q₀) := funext fun k => congrFun t (.inr k)
  rw [← sub_eq_zero,← map_sub] at e
  change extract Seam.sizes ((freeze s z).rows h₀ - leading p₀ q₀) = 0 at e
  exact (extract_zero.mp e) i

end
end EPI.Incidence.Coble.Rigidity
