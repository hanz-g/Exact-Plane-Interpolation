import EPIPaperINormalRay

/-! Projective parametrizations of the strict line and exceptional lines on the original side of the central fiber. -/
namespace EPI.Incidence.Coble.SpecialNode
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image Bridge EPI.Leading
variable {K : Type*} [Field K] {m : ℕ} {z : Fin 2 → K} {S : Expansion K m}

open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.FastCurve
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    (V : Cover T s)

abbrev Index := Option (Fin 9)
def OldPoint (e : FieldOfDefinition →+* K) (F : Window K → Expansion K m) :=
  {p : Window K // Allowed e p ∧ OnOld (F p) p.xy}

def glueOld (e : FieldOfDefinition →+* K) (F : Window K → Expansion K m) : Setoid (OldPoint e F) :=
  Setoid.comap Subtype.val ⟨SamePoint,same_point_equiv⟩

abbrev OldPoints (e : FieldOfDefinition →+* K) (F : Window K → Expansion K m) :=
  Quotient (glueOld e F)

def slowCoord (a : Option K) : OldPoint e (slow V) :=
  ⟨.first (side a) (dirCoord a),dir_zero a,
    (slow_exactly V (p:=.first (side a) (dirCoord a)) (dir_zero a)).mpr ⟨_,_,rfl⟩⟩

def fastWindow : Index × Option K → Window K
  | (none,none) => .first 1 0
  | (none,some x) => .plane (.back ![x,0])
  | (some r,a) => .old r (side a) (dirCoord a)

theorem first_iff (i : Fin 2) (l : z 0 = 0) :
    OnOld (fast V (.first i z)) z ↔ i = 1 ∧ z = 0 := by
  change eval z (residualRows (T.first i) 0) = 0 ↔ _
  rw [CenterMeet.first_line V,(ray_diff _ _ z 0).1]
  fin_cases i
  · simp [PlaneBlowup.ray]
  exact ⟨fun h => ⟨rfl,funext fun j => by fin_cases j;exact l;exact h⟩,fun h => congrFun h.2 1⟩

variable [CharZero K]

def fastCoord (a : Index × Option K) : OldPoint e (fast V) :=
  ⟨fastWindow a,by
    rcases a with ⟨_|r,y⟩
    · cases y with
      | none => exact ⟨rfl,(first_iff V 1 (z:=0) rfl).mpr ⟨rfl,rfl⟩⟩
      | some x => exact ⟨⟨trivial,line_off e (z:=![x,0]) rfl⟩,
          (plane_line V (.back ![x,0])).mpr rfl⟩
    exact ⟨dir_zero y,old_always V r _ (dir_zero y)⟩⟩

end
end EPI.Incidence.Coble.SpecialNode
