import EPI.TransverseTransfer

/-! Every slow obstruction can be prescribed, then every fast obstruction can be corrected without changing the slow one. -/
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

def fastAt (h : K) (X₀ : Input → K) := sectionAt (decode X₀) h
def newMarks (h : K) (X₀ : Input → K) := actualSites (decode X₀) h

def slowAt (X₀ : Input → K) (q : R K) (c : K) :=
  (decode X₀).sextic + c • (q*q)

theorem unchanged (h : K) (X₀ : Input → K) :
    SameNine (decode X₀).sites (newMarks h X₀) :=
  fun _ a => Function.update_of_ne a _ _

theorem old_onto (o : Onto h₀ X₀) (Y : Values K J) :
    ∃ z, Realize (decode X₀).sites J (decode X₀).sextic (oldMotion X₀ z) Y := by
  let y : Output → K := Sum.elim (Sum.elim Y 0) 0
  obtain ⟨z,t⟩ := o y
  exact ⟨z,read_sextic (funext fun i => congrFun t (.inl (.inl i)))⟩

theorem slow_onto (o : Onto h₀ X₀)
    (k : Actual (newMarks h₀ X₀) nine q) (t : Full (newMarks h₀ X₀) nine) (c : K) :
    Function.Surjective (differential (newMarks h₀ X₀) slow (slowAt X₀ q c)) := by
  intro b
  obtain ⟨a,rfl⟩ := Rigidity.obstruction_onto _ _ b
  obtain ⟨z,w⟩ := old_onto o (localJets (decode X₀).sites J a)
  exact ⟨_,transfer k t (unchanged h₀ X₀) (same_nine h₀ X₀ z) c (differential_iff.mpr w)⟩

theorem with_slow_fixed (o : Onto h₀ X₀) (n : h₀ ≠ 0)
    (k : Actual (newMarks h₀ X₀) nine q) (t : Full (newMarks h₀ X₀) nine) (c : K)
    (y : Coker (newMarks h₀ X₀) fast) :
    ∃ dx, differential (newMarks h₀ X₀) fast (fastAt h₀ X₀) dx = y ∧
      differential (newMarks h₀ X₀) slow (slowAt X₀ q c) dx = 0 := by
  obtain ⟨a,rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨z,b,p⟩ := fast_onto o n a
  exact ⟨_,p.obstruct,slow_kernel k t (unchanged h₀ X₀) (same_nine h₀ X₀ z) c b⟩

def jointMap (v : Ten → K × K) (f p : R K) :
    Motion K →ₗ[K] Coker v fast × Coker v slow :=
  (differential v fast f).prod (differential v slow p)

theorem independent (o : Onto h₀ X₀) (n : h₀ ≠ 0)
    (k : Actual (newMarks h₀ X₀) nine q) (t : Full (newMarks h₀ X₀) nine) (c : K) :
    Function.Surjective (jointMap (newMarks h₀ X₀) (fastAt h₀ X₀) (slowAt X₀ q c)) := by
  rintro ⟨a,b⟩
  obtain ⟨u,h⟩ := slow_onto o k t c b
  obtain ⟨w,j,l⟩ := with_slow_fixed o n k t c
    (a - differential (newMarks h₀ X₀) fast (fastAt h₀ X₀) u)
  refine ⟨u+w,Prod.ext ?_ ?_⟩
  · change differential (newMarks h₀ X₀) fast (fastAt h₀ X₀) (u+w) = a
    rw [map_add,j,add_sub_cancel]
  change differential (newMarks h₀ X₀) slow (slowAt X₀ q c) (u+w) = b
  rw [map_add,h,l,add_zero]

end
end EPI.Incidence.Coble.Transverse
