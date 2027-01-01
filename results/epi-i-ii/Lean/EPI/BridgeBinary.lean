import EPI.NormalArcExample

/-! Binary substitution over two successive coefficient rings. The outside variables will follow the two coordinates of the modified normal direction. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked EPI.Incidence.Coble.Cusp
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}


abbrev Bin (A : Type*) [CommRing A] := MvPolynomial (Fin 2) A

def atPair (a b : A) : Bin A →+* A := eval ![a,b]
def plug (u v : Bin A) : Bin A →+* Bin A := (aeval ![u,v]).toRingHom

variable {F : Bin A}

@[simp] theorem pair_const (a b c : A) : atPair a b (C c) = c := eval_C c
@[simp] theorem pair_left (a b : A) : atPair a b (X 0) = a := by simp [atPair]
@[simp] theorem pair_right (a b : A) : atPair a b (X 1) = b := by simp [atPair]

theorem map_pair (φ : A →+* B) (a b : A) (F : Bin A) :
    φ (atPair a b F) = atPair (φ a) (φ b) (MvPolynomial.map φ F) := by
  let f := φ.comp (atPair a b)
  let g := (atPair (φ a) (φ b)).comp (MvPolynomial.map φ)
  have l : f = g := by
    ext i
    · simp [f,g]
    · fin_cases i <;> simp [f,g]
  exact DFunLike.congr_fun l F

theorem pair_plug (a b : A) (u v F : Bin A) :
    atPair a b (plug u v F) = atPair (atPair a b u) (atPair a b v) F := by
  have l : (atPair a b).comp (plug u v) = atPair (atPair a b u) (atPair a b v) := by
    ext i
    · simp [plug]
    · fin_cases i <;> simp [plug]
  exact DFunLike.congr_fun l F

theorem pair_scale (h : F.IsHomogeneous m) (t a b : A) :
    atPair (t*a) (t*b) F = t^m * atPair a b F := by
  have q : t • ![a,b] = ![t*a,t*b] := by funext i;fin_cases i <;> rfl
  simpa only [q,atPair] using h.eval_smul t ![a,b]

theorem plug_hom {u v : Bin A} (h : F.IsHomogeneous m) (i : u.IsHomogeneous n)
    (j : v.IsHomogeneous n) : (plug u v F).IsHomogeneous (n*m) :=
  h.aeval ![u,v] (fun t => by fin_cases t;exact i;exact j)

end
end EPI.Incidence.Coble.Bridge
