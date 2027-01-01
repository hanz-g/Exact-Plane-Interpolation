import EPI.FastSmoothFirstFiber

/-! Every strict-transform chart of the fast member passes the Jacobian test. The statement is uniform over the chosen lifted solution. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {x₀ : Point K} {r₀ w₁ : Levels → R K} {y₀ : Fin 2 → K}
variable {A₀ B₀ C₀ D₀ k₀ k₁ : K} {q₀ Q₀ : Bin K}
variable {w₂ g₂ : Levels → R L} {g₁ : Levels → R K}
variable {old moved : Ten → L × L} {S : Fin 3 → L}
variable {i₀ : Fin 2} {p₁ : K × K} {w₀ v₀ : Fin 2 → K}
variable {t₁ : Deformation π}
variable {k₁₀ : Ten}
variable {j₀ : Levels}
variable {s₀ : Data K} {s₁ : Data L} {i : Fin 2}
variable {H₀ : Bin K} {Y₀ : Fin 2 → Bin K}
variable {f₀ : R K} {s t₀ : Rat K} {W₀ : Levels → R K}
variable {y : Input → PowerSeries K} {M : Model K}

set_option maxRecDepth 6000 in
theorem Deformation.near [CharZero K] [IsAlgClosed K] (t : Deformation π)
    (b : Actual t.marks fast t.fastCurve) (j : Ten) :
    Near π (t.marks j) (ordersOf fast j) t.fastCurve := by
  by_cases r : j = 0
  · subst j
    exact t.first (b.order 0).1 (first_regular t.e t.seed t.aligned t.equation t.center.jets)
  exact t.nine b j r

theorem Deformation.smooth [CharZero K] [IsAlgClosed K] (t : Deformation π)
    (b : Actual t.marks fast t.fastCurve)
    (p : MarkedPair π (site (point t.e)) t.marks) :
    SmoothMarked t.marks fast t.fastCurve := Deformation.reduction b p (t.near b)

def ofSolution (m : Model K) (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (a : Aligned (point e) (direction z (affine F)))
    (d : Seed (point e) w₁ r₀) (k : Center (point e) (affine F) z w₁ g₁)
    (t : Solution (base (point e) (affine F) z w₁ g₁) y) : Deformation m.place := by
  have v := t.lifted k (generic_inj K)
  have b := t.specializes k.bound (generic_inj K)
  refine ⟨e,F,w₁,r₀,g₁,z,genericMap K PowerSeries.X,generic (genericMap K) y,m.normalize,l,d,a,
    k,step_ne (generic_inj K),decode_bound _,?_,?_⟩
  · exact ⟨v.line,m.marks v.marked,v.first,m.change v.parameter,fun i => m.change (v.special i),
      v.sextic,fun r i => m.change (v.plane r i),v.layer_mem,v.displacement,v.local_eq⟩
  exact ⟨m.marks b.marks,fun i => m.change (b.equation i),fun i => m.change (b.velocity i),
    fun r i => m.change (b.layers r i),fun r i => m.change (b.aux r i)⟩

end
end EPI.Incidence.Coble.FastSmooth
