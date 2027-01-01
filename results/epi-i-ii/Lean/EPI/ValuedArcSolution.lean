import EPI.ValuedArcNine

/-! Recover the pencil on the very same simultaneous arc. No choice of a second geometric generic point or of a second deformation is needed. -/
namespace EPI.Incidence.Coble.ValuedArc
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Incidence.Coble.MarkedSlice
variable {u₀ : Fin 2 → K} {w₀ r₀ g₀ : Levels → R K} {y : Input → PowerSeries K}
variable {m : Model K} {v' : Ten → L × L} {f' s' : R L}
variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem Model.marks (m : Model K) {v : Ten → K × K} {w : Ten → Geometric K × Geometric K}
    (b : MarkedPair (standard K) v w) : MarkedPair m.place v w :=
  fun i => ⟨m.change (b i).1,m.change (b i).2⟩

theorem solution_pencil (m : Model K) (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (a : Aligned (point e) (direction u₀ (affine F)))
    (k : Center (point e) (affine F) u₀ w₀ g₀)
    (t : Solution (base (point e) (affine F) u₀ w₀ g₀) y) :
    ∃ q c, Pencil m.place e F (generic (genericMap K) y).sites (marks (genericMap K) y)
      (generic (genericMap K) y).sextic q c := by
  have v := t.lifted k (generic_inj K)
  have r := Rigidity.rigid e l a k (generic_inj K) t
  have g : At m.place u₀ (generic (genericMap K) y).velocity :=
    fun i => m.change ((t.specializes k.bound (generic_inj K)).velocity i)
  exact pencil e l a g (fun i => m.change (v.special i)) v.sextic (m.marks v.marked)
    (m.marks r.1.marks) (unchanged _ _) v.first (Function.update_self ..)
      (m.change v.parameter) (step_ne (generic_inj K))

structure NodalPair (π : Place A K L) (x : Point K) (v : Ten → L × L)
    (f s : R L) : Prop extends RegularPair π x v f s where
  nodes : NineNodes v s

theorem solution_nodes (m : Model K) (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (a : Aligned (point e) (direction u₀ (affine F)))
    (d : Seed (point e) w₀ r₀) (k : Center (point e) (affine F) u₀ w₀ g₀)
    (t : Solution (base (point e) (affine F) u₀ w₀ g₀) y) :
    ∃ s, NodalPair (standard K) (point e) (marks (genericMap K) y) (fastForm (genericMap K) y) s := by
  obtain ⟨q,c,b⟩ := solution_pencil m e l a k t
  have r := Rigidity.rigid e l a k (generic_inj K) t
  have v := t.lifted k (generic_inj K)
  have j := t.joint k (generic_inj K) (affine_sextic e l).1 a
  have o := generic_onto (generic_inj K) t (Smoothing.surjective e l a d k)
  obtain ⟨G,g,h⟩ := r.1.slow_prime
  obtain ⟨s,p⟩ := actual_of_one r.1.slow_dim g h b.member b.not_zero
  have y₀ := (Transverse.choice v.marked r.1.marks).1
  have u : MarkedResult (standard K) (point e) (marks (genericMap K) y)
      (fastForm (genericMap K) y) ((generic (genericMap K) y).sextic + c • (q*q)) :=
    ⟨r,j.section_mem,j.nonzero,s,p,independent o (step_ne (generic_inj K)) b.cubic y₀ c⟩
  obtain ⟨z,w⟩ := FastCurve.prime e l a k t
  exact ⟨_,regular_pair ⟨u,z,w,FastCurve.distinct z s w p,Germ.charts u⟩,b.nine m.normalize⟩

theorem geometric_nodes (e : FieldOfDefinition →+* K) :
    ∃ v f s, NodalPair (standard K) (point e) v f s := by
  obtain ⟨m⟩ := model_exists K
  obtain ⟨F,z⟩ := sextic (opens e) (point_solves e)
  obtain ⟨_,_,_,_,_,a,d,b,t,_⟩ := simultaneous e z
  exact ⟨_,_,solution_nodes m e z a d b t⟩

theorem complex_nodes :
    ∃ v f s, NodalPair (standard ℂ) (Marked.marked ℂ) v f s := geometric_nodes _

end
end EPI.Incidence.Coble.ValuedArc
