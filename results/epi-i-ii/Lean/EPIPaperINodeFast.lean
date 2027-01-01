import EPIPaperISeamUnmarked

/-! Classify all first-order obstructed representatives of the fast special fibre, before passing to the overlap quotient. -/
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

def Singular (e : FieldOfDefinition →+* K) (A : Window K → Expansion K m) :=
  {p : Window K // Allowed e p ∧ Blocked (A p) p.xy}

def fromFast : Location K → Window K
  | .plane z => .plane (.back z)
  | .above r i z => .old r i z

omit [Field K] in
theorem fromFast_inj : Function.Injective (fromFast (K:=K)) := by
  intro a b
  cases a <;> cases b <;> simp [fromFast]

variable [CharZero K]

theorem fast_allowed (a : Places T) : Allowed e (fromFast a.val) := by
  rcases a with ⟨a,m,n⟩
  cases a with
  | plane z => exact ⟨trivial,unmarked (T:=T) n⟩
  | above _ _ _ => exact m

def fastNode (a : Places T) : Singular e (fast V) :=
  ⟨fromFast a.val,fast_allowed a,by
    rcases a with ⟨a,_,h⟩
    cases a <;> exact node_blocked h⟩

theorem fast_inj : Function.Injective (fastNode V) :=
  fun _ _ e => Subtype.ext (fromFast_inj (congrArg Subtype.val e))

theorem fast_surj [IsAlgClosed K] : Function.Surjective (fastNode V) := by
  rintro ⟨b,p,w⟩
  have h := (blocked_iff (regular_both V b p).2.1).mp w
  cases b with
  | plane b =>
    obtain ⟨z,rfl⟩ := blocked_plane V b p w
    exact ⟨⟨.plane z,trivial,h⟩,rfl⟩
  | old r i z => exact ⟨⟨.above r i z,p,h⟩,rfl⟩
  | first i z => exact ((first_clear V i p) w).elim

def fastEquiv [IsAlgClosed K] : Places T ≃ Singular e (fast V) :=
  Equiv.ofBijective _ ⟨fast_inj V,fast_surj V⟩

end
end EPI.Incidence.Coble.SpecialNode
