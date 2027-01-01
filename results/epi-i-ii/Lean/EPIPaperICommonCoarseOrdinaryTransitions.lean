import EPIPaperICommonOverlapClosedCoefficients
import EPIPaperICommonCoarsePowersAtNodes

/-! I, §7.5. Actual Laurent orders through duals, products and all power columns, retaining the change by a power-series unit. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
    {f : formalRing (X.presheaf.stalk x) →+* SpecialChart K}
    {p q : formalRing (X.presheaf.stalk x)} {m j : ℕ} {ξ : K}
    (s : Uniformization (localBase π x) f p q m) (h : IsPrimitiveRoot ξ m)
    {a b : ℤ}
attribute [local instance] weightModule

section
/-! I, §7.5. Track the unit as well as the signed power in a Laurent transition. -/
open Pole
variable {v w : LaurentSeries K} {d e : ℤ}

/-- The signed order, including the unit factor. The unit is retained
for simultaneous changes of the two branch bases. -/
def HasOrder (v : LaurentSeries K) (d : ℤ) : Prop :=
  ∃ u : (PowerSeries K)ˣ, v = seriesIn K u * seriesIn K PowerSeries.X ^ d

theorem variable_ne_zero : seriesIn K PowerSeries.X ≠ 0 :=
  fun t => PowerSeries.X_ne_zero (seriesIn_injective K (t.trans (map_zero _).symm))

theorem HasOrder.ne (a : HasOrder v d) : v ≠ 0 := by
  obtain ⟨u,rfl⟩ := a
  exact mul_ne_zero (u.isUnit.map (seriesIn K)).ne_zero (zpow_ne_zero _ variable_ne_zero)

theorem HasOrder.one : HasOrder (1 : LaurentSeries K) 0 :=
  ⟨1,by rw [Units.val_one,map_one,zpow_zero,mul_one]⟩

theorem HasOrder.unit {u : PowerSeries K} (h : IsUnit u) : HasOrder (seriesIn K u) 0 :=
  ⟨h.unit,by rw [h.unit_spec,zpow_zero,mul_one]⟩

theorem HasOrder.mul (a : HasOrder v d) (b : HasOrder w e) : HasOrder (v*w) (d+e) := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  exact ⟨u*t,by rw [Units.val_mul,map_mul,zpow_add₀ variable_ne_zero]; ring⟩

theorem HasOrder.inv (a : HasOrder v d) : HasOrder v⁻¹ (-d) := by
  obtain ⟨u,rfl⟩ := a
  refine ⟨u⁻¹,?_⟩
  rw [mul_inv,zpow_neg]
  exact congrArg (· * _) (inv_eq_of_mul_eq_one_right
    (show seriesIn K u * seriesIn K (↑(u⁻¹) : PowerSeries K) = 1 by
      rw [← map_mul,Units.mul_inv,map_one]))

theorem HasOrder.div (a : HasOrder v d) (b : HasOrder w e) : HasOrder (v/w) (d-e) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact a.mul b.inv
end

section
/-! I, §7.5. A signed Laurent comparison on any principal branch overlap. -/
open Pole Overlap
variable {i : Y ⟶ X} {T : Y.Opens} {s h} {d e : ℤ}

/-- The branch field is reached both from the ordinary open of the
closed fibre and from the completed chart of the total family. -/
structure Branch (i : Y ⟶ X) (T : Y.Opens) (U : X.Opens)
    (s : Uniformization (localBase π x) f p q m) where
  point : x ∈ U
  side : Fin 2
  aff : IsAffineOpen U
  W : Y.Opens
  near : W ≤ T
  far : W ≤ i ⁻¹ᵁ U
  principal : ∃ t : Γ(Y,i ⁻¹ᵁ U), W = Y.basicOpen t
  γ : Γ(Y,W) →+* LaurentSeries K
  scalar : ∀ z, γ (i.appLE U W far z) =
    seriesIn K (nodeBranch K side (specialize K (s.φ (atHat x point z))))

namespace Branch
variable (u : Branch i T U s)

def read (l : Chart s h M a) (z : Γ(M,U)) : LaurentSeries K :=
  seriesIn K (nodeBranch K u.side (specialize K (l (germHat M x u.point z)).val))

def ordinary (v : OnFibre i M T) (z : Γ(M,U)) : LaurentSeries K :=
  u.γ (v.value u.near u.far z)

def Compares (v : OnFibre i M T) (l : Chart s h M a) (w : LaurentSeries K) : Prop :=
  ∀ z : Γ(M,U), u.read l z = w * u.ordinary v z

def Order (v : OnFibre i M T) (l : Chart s h M a) (d : ℤ) : Prop :=
  ∃ w, HasOrder w d ∧ u.Compares v l w

theorem nonzero [IsClosedImmersion i] [M.IsQuasicoherent] (v : OnFibre i M T) :
    ∃ z : Γ(M,U), u.ordinary v z ≠ 0 := by
  obtain ⟨_,e⟩ := u.principal
  obtain ⟨z,w⟩ := v.value_unit u.near u.far u.aff e
  exact ⟨z,(w.map u.γ).ne_zero⟩

end Branch
end

section
/-! I, §7.5. Apply a total Hom section to one ordinary generator with a nonzero coefficient to subtract the branch orders. -/
open Pole Overlap
variable {i : Y ⟶ X} {T : Y.Opens} {s h} {d e : ℤ}
namespace Branch
variable {u : Branch i T U s} {v : OnFibre i M T} {w : OnFibre i N T}
  {l : Chart s h M a} {r : Chart s h N b}

theorem unit (u : Branch i T U s) (h : IsPrimitiveRoot ξ m) :
    u.Order (fibreUnit i T) (unitChart s h) 0 := by
  refine ⟨1,HasOrder.one,fun z => ?_⟩
  rw [one_mul]
  let t : Γ(X,U) := z
  exact (congrArg (fun p => seriesIn K (nodeBranch K u.side (specialize K p)))
    (unitChart_germ s h u.point t)).trans
    ((u.scalar t).symm.trans (congrArg u.γ (value_of_unit u.near u.far t).symm))

theorem Order.reindex {a' : ℤ} (g : u.Order v l d) (ha : a = a') :
    u.Order v (Descent.reindex s h ha l) d := g

variable [IsClosedImmersion i] [IsLocallyNoetherian X]
    [M.IsFinitePresentation] [N.IsFinitePresentation]

theorem Order.hom (g : u.Order v l d) (f : u.Order w r e) :
    u.Order (v.hom w) (homChart s h l r) (e-d) := by
  obtain ⟨b₀,hb,bb⟩ := f
  obtain ⟨a₀,ha,aa⟩ := g
  obtain ⟨z,hz⟩ := u.nonzero v
  refine ⟨b₀/a₀,hb.div ha,fun t => ?_⟩
  let y := localApply M N t (𝟙 U) z
  have h₁ : u.read (homChart s h l r) t * u.read l z = u.read r y := by
    unfold read y
    rw [← map_mul,← map_mul,← map_mul,homChart_germ]
  have h₂ : u.ordinary w y = u.ordinary (v.hom w) t * u.ordinary v z := by
    unfold ordinary y
    rw [v.eval u.near u.far w,map_mul]
  apply mul_right_cancel₀ (show u.read l z ≠ 0 from (aa z).symm ▸ mul_ne_zero ha.ne hz)
  rw [h₁,bb,h₂,aa,div_eq_mul_inv]
  calc
    _ = b₀ * (u.ordinary (v.hom w) t * u.ordinary v z) * (a₀⁻¹ * a₀) := by
      rw [inv_mul_cancel₀ ha.ne,mul_one]
    _ = _ := by ring

end Branch
end

section
/-! I, §7.5. Orders of every corrected column, using the same changes of basis as the special fibre. -/
open Pole Overlap
variable {i : Y ⟶ X} {T : Y.Opens} {s h} {d e : ℤ}
namespace Branch
variable {u : Branch i T U s} {v : OnFibre i M T} {w : OnFibre i N T}
  {l : Chart s h M a} {r : Chart s h N b}
variable [IsClosedImmersion i] [IsLocallyNoetherian X]
    [M.IsFinitePresentation] [N.IsFinitePresentation]

theorem Order.dual (g : u.Order v l d) :
    u.Order v.dual (dualChart s h l) (-d) := by
  have := finite_unit X
  have v := (g.hom (u.unit h)).reindex (zero_sub a)
  rw [zero_sub d] at v
  exact v

theorem Order.prod (g : u.Order v l d) (f : u.Order w r e) :
    u.Order (v.prod w) (productChart s h l r) (d+e) := by
  have := finite_dual M
  have v := (g.dual.hom f).reindex (show b - -a = a+b by abel)
  rw [show e - -d = d+e by abel] at v
  exact v

theorem Order.rep (g : u.Order v l d) (f : u.Order w r e) (n : ℕ) :
    u.Order (v.rep w n) (powerChart s h l r n) (n*d+e) := by
  induction n with
  | zero =>
    rw [show ((↑(0:ℕ):ℤ)*d+e) = e by simp,powerChart]
    exact f
  | succ n ih =>
    have := repeated_finite (M:=M) (N:=N) n
    have a := g.prod ih
    rw [show d + (n*d+e) = ((↑(n+1) : ℤ)*d+e) by push_cast; ring] at a
    rw [powerChart]
    exact a

theorem Order.col [P.IsFinitePresentation]
    {v₀ : OnFibre i P T} {c : ℤ} {z : Chart s h P c} {d₀ : ℤ}
    (g : u.Order v l d) (f : u.Order w r e) (t : u.Order v₀ z d₀) (n : ℕ) (j : Fin (n+1)) :
    u.Order (v.col w v₀ n j) (powerColumn s h l r z n j)
      (columnWeight d e d₀ n j) := by
  have := repeated_finite (M:=N) (N:=P) j.val
  exact g.rep (f.rep t j.val) (n-j.val)

end Branch
end

end
end EPI.FastChain.Coarse
