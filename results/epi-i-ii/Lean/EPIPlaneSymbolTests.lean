import EPIPlaneSymbolContraction

/-! Work entirely in the original plane coordinates at every mark. -/
namespace EPI.Incidence.Coble.TwoWeights.CentralJets
noncomputable section
set_option autoImplicit false
open MvPolynomial EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam PlaneBlowup MarkedSlice
universe u
variable {K : Type u} [Field K] {m n : ℕ}
  {v : Ten → K × K} {A : Div} {f : Bin K}
attribute [local instance 2100] Field.toCommRing
variable (U : Actual v A f) (D : Div) (l : Ten) (z : TestRow A → K)

def translateAt (v : Ten → K × K) (f : Bin K) (z : TestRow A → K) (l : Ten) (m : ℕ) :=
  shiftMap (AlgHom.id K (Coord f)) 1 (res f (representative v z l)) m

def planeTests (v : Ten → K × K) (f : Bin K) (D : Div) (z : TestRow A → K) (m : ℕ) :
    Submodule K (Fin (m+1) → Coord f) :=
  ⨅ l : Ten, Submodule.comap (translateAt v f z l m)
    ((filtered (fun j => jetIdeal f (v l) (depth A D l j)) m).restrictScalars K)

variable [Infinite K]

theorem chart_at (i : Fin 2) (u : Fin (m+1) → Coord f) :
    u ∈ localTest U D l i _ rfl (correction z l i) m ↔
    ∀ j : Fin (m+1), res _ (X 0) ^ depth A D l j ∣
      trace U l i _ rfl (translateAt v f z l m u j) := by
  let H := chartEq v A f l i
  let T := trace U l i H rfl
  let r := res H (X 0)
  let g := representative v z l
  let b := res H (blow (v l) i g)
  let w := T ∘ u
  obtain ⟨y,e⟩ := representative_chart (v := v) l z i
  have a : res H (correction z l i) = b - r ^ ordersOf A l * res H y := by
    rw [e,map_sub,map_mul,map_pow]
  change (∀ j, shift (res H (X 0 ^ ordersOf A l)) (res H (correction z l i)) w j ∈
    Ideal.span ({res H (X 0 ^ ordersOf D l)} : Set (Coord H))) ↔ _
  simp only [Ideal.mem_span_singleton,map_pow,a]
  rw [same_tests]
  refine forall_congr' fun j => ?_
  have c := map_shift T.toRingHom 1 (res f g) u j
  rw [map_one] at c
  change r ^ ordersOf D l ∣ shift (r ^ ordersOf A l) b w j ↔
    r ^ depth A D l j ∣ T.toRingHom (shift 1 (res f g) u j)
  rw [c]
  exact radial_hasse (Radial.radius_regular_on (U.order l) i) b w j

theorem charts_plane (m : ℕ) :
    charts U D z m = planeTests v f D z m := by
  apply iInf_congr
  intro l
  ext u
  rw [Submodule.mem_iInf]
  simp only [chart_at]
  change _ ↔ ∀ j : Fin (m+1), translateAt v f z l m u j ∈ jetIdeal f (v l) (depth A D l j)
  rw [forall_comm]
  exact forall_congr' fun j => (jet_on_charts U l _ _).symm

end
end EPI.Incidence.Coble.TwoWeights.CentralJets
