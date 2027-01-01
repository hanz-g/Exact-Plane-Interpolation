import EPIPaperICommonOverlapFromFrameToStalk

/-! I, §7.5. Identify every Laurent evaluation on a principal overlap with the normalized arc. Compute the completed transition of an ordinary line. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. The chosen Laurent homomorphism on any principal chart is evaluation on the actual punctured arc. -/
open IsLocalRing EPI.Incidence.Coble.TwistedNode Pole
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
open Coordinate
variable {K : Type u} [Field K] {Z : Scheme.{u}} {ρ : Z ⟶ Spec (.of K)}
    {o : Spec (.of K) ⟶ Z} {b : Y ⟶ Spec (.of K)} {D : FourPoint ρ o b}
    {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K} {W : Y.Opens}
    {β : Γ(Y,W) →+* PowerSeries K}

theorem read_on_overlap (r : ChartOverlap A β φ)
    {z : Spec (.of (PowerSeries K)) ⟶ Y} (v : z (closedPoint (PowerSeries K)) ∈ W)
    (e : β = Completion.read z v) :
    ∃ u : genericArc z (closedPoint (LaurentSeries K)) ∈ r.W,
      r.γ = Completion.read (genericArc z) u := by
  have t (s : Γ(Y,W)) : Completion.read (genericArc z) (Overlap.generic_in z v) s =
      seriesIn K (β s) :=
    (Completion.read_base z (seriesIn K) v _ s).trans (congrArg (fun h => seriesIn K (h s)) e.symm)
  have u : genericArc z (closedPoint (LaurentSeries K)) ∈ r.W := by
    rw [r.eq,read_mem (Overlap.generic_in z v) r.t,t]
    exact fun h => r.nonzero (seriesIn_injective K (h.trans (map_zero _).symm))
  refine ⟨u,?_⟩
  let : Algebra Γ(Y,W) Γ(Y,r.W) := (baseMap r.k).toAlgebra
  let : IsLocalization.Away r.t Γ(Y,r.W) := r.n.isLocalization_of_eq_basicOpen r.t r.k r.eq
  apply IsLocalization.ringHom_ext (Submonoid.powers r.t)
  exact RingHom.ext fun s => (r.local_read s).trans ((read_res r.k u s).trans (t s)).symm
end

section
/-! I, §7.5. A free stalk coordinate contributes only one fixed unit to the branch value of every section. -/
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
    {f : formalRing (X.presheaf.stalk x) →+* SpecialChart K}
    {p q : formalRing (X.presheaf.stalk x)} {m j : ℕ} {ξ : K}
    (s : Uniformization (localBase π x) f p q m) (h : IsPrimitiveRoot ξ m)
    {a b : ℤ}
attribute [local instance] weightModule
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (LineFrame shrink)
open Overlap Pole
variable {i : Y ⟶ X} {T : Y.Opens} {s}
    (u : Branch i T U s)
    (e : M.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x)
    (n : LineFrame M V)

/-- Branch restriction before passing to the Laurent field. -/
def Branch.atStalk : X.presheaf.stalk x →+* PowerSeries K :=
  (nodeBranch K u.side).toRingHom.comp ((specialize K).comp
    (s.φ.comp (algebraMap _ (formalRing (X.presheaf.stalk x)))))

theorem Branch.generator_unit (v : x ∈ V) :
    HasOrder (seriesIn K (u.atStalk (e (M.presheaf.germ V x v n.section₀)))) 0 :=
  HasOrder.unit ((frame_germ_unit e n v).map u.atStalk)

theorem Branch.read_local (v : x ∈ V) (j : V ⟶ U) {z : Γ(M,U)} {r : Γ(X,V)}
    (b : shrink M j z = r • n.section₀) :
    u.read (ofFrame s h e) z =
      seriesIn K (u.atStalk (e (M.presheaf.germ V x v n.section₀))) *
        seriesIn K (u.atStalk (X.presheaf.germ V x v r)) := by
  rw [Branch.read,ofFrame_germ]
  change seriesIn K (u.atStalk (e (M.presheaf.germ U x u.point z))) = _
  rw [local_coefficient e n u.point v j b,map_mul,map_mul,mul_comm]
end

section
/-! I, §7.5. The entire Laurent transition for a line is its normalized transition times one unit. -/
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
    {f : formalRing (X.presheaf.stalk x) →+* SpecialChart K}
    {p q : formalRing (X.presheaf.stalk x)} {m j : ℕ} {ξ : K}
    (s : Uniformization (localBase π x) f p q m) (h : IsPrimitiveRoot ξ m)
    {a b : ℤ}
attribute [local instance] weightModule
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (LineFrame shrink)
open Overlap Pole
variable {i : Y ⟶ X} {T : Y.Opens} {s}
    (u : Branch i T U s)
    (e : M.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x)
    (n : LineFrame M V)
open Coordinate
variable {z : Spec (.of (PowerSeries K)) ⟶ Y} (g : OnFibre i M T)
    {d : ℤ}

theorem Branch.from_local (v : x ∈ V) (l : V ⟶ U)
    (w : genericArc z (closedPoint (LaurentSeries K)) ∈ u.W)
    (q : z (closedPoint (PowerSeries K)) ∈ i ⁻¹ᵁ V)
    (γ : ∀ r, u.γ r = ramify K s.nz (Completion.read (genericArc z) w r))
    (β : ∀ r, u.atStalk (X.presheaf.germ V x v r) =
      PowerSeries.expand m s.nz (Completion.read z q (i.app V r)))
    (o : HasOrder (ratioAt (genericArc z) g.gen₀ (n.onPreimage i) (u.near w)
      (generic_in z q)) d) :
    u.Order g (ofFrame s h e) (m*d) := by
  have r := (u.generator_unit e n v).mul (o.ramified s.nz)
  rw [zero_add] at r
  refine ⟨_,r,fun t => ?_⟩
  obtain ⟨a,ha⟩ := n.at_self.surjective (shrink M l t)
  have b : shrink M l t = a • n.section₀ := ha.symm
  have d := g.read_value u.near u.far (genericArc z) w (generic_in z q) b
  rw [u.read_local h e n v l b,mul_assoc,Branch.ordinary,γ,← map_mul (ramify K s.nz),d,β]
  exact congrArg (_ * ·) ((ramify_series s.nz _).symm.trans
    (congrArg (ramify K s.nz) ((Completion.read_base z (seriesIn K) q (generic_in z q)
      (i.app V a)).symm.trans (Completion.read_comp (genericArc z) i (generic_in z q) a).symm)))
end

section
/-! I, §7.5. A completed node reads the two actual arcs on every open through the centre. -/
open IsLocalRing Coordinate
open FirstRank (CompletedNode)
variable {K : Type u} [Field K] {d : ℕ} {y : Y} {F : Y.Modules}
    {c : CompletedNode K F y d} {v w : Spec (.of (PowerSeries K)) ⟶ Y}

def ReadsArc (c : CompletedNode K F y d) (a : Fin 2)
    (v : Spec (.of (PowerSeries K)) ⟶ Y) : Prop :=
  ∀ {N : Y.Opens} (s : y ∈ N), ∃ r : v (closedPoint (PowerSeries K)) ∈ N,
    c.coarse s a = Completion.read v r

theorem reads_pair (t : Completion.PairedAt y v w) (e : c.e = t.equiv) :
    ReadsArc c 0 v ∧ ReadsArc c 1 w := by
  constructor
  · intro N s
    exact ⟨_,(coarse_eq_read t e s).1⟩
  intro N s
  exact ⟨_,(coarse_eq_read t e s).2⟩
end

section
/-! I, §7.5. The marked normalization frame gives exact Laurent order on the completed branch of the family. -/
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent Pole
open FirstRank (CompletedNode)
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
  {m d : ℕ} {y : Y} {i : Y ⟶ X} [IsClosedImmersion i] {F : Y.Modules}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  {p q : formalRing (X.presheaf.stalk (i y))} {t : Completion.PairedAt y v w}
  (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  {c : CompletedNode K F y d} (e : c.e = t.equiv)
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
  {b : Y ⟶ Spec (.of K)} {D : FourPoint ρ o b}
  {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
  {a : Fin 2} {hy : i y ∈ U} (r : Coordinate.ChartOverlap A (c.coarse (N:=i ⁻¹ᵁ U) hy a) φ)
open Coordinate Overlap
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (line_affine)
variable {τ : Spec (.of (PowerSeries K)) ⟶ S} {l : ℤ}
    {ξ : K} (h : IsPrimitiveRoot ξ m)

/-- Specialize an ordinary line to the *specified* axis.  On the
cover its order acquires exactly the ramification factor. -/
theorem order_on_axis (u : IsAffineOpen U) (L : InvertibleSheaf X)
    (g : OnFibre i L.obj D.O) (o : ArcOrder τ (g.gen₀.onPreimage D.ν) l)
    (b : ReadsArc c a (τ ≫ D.ν)) :
    (on_axis s e u r).Order g (lineChart s h L) (m*l) := by
  obtain ⟨z,β⟩ := b (N:=i ⁻¹ᵁ U) hy
  obtain ⟨w₀,δ⟩ := read_on_overlap r z β
  obtain ⟨V,_,v₀,j,⟨n⟩⟩ := line_affine L hy
  obtain ⟨q₀,α⟩ := b (N:=i ⁻¹ᵁ V) v₀
  have z₀ := o.compare_down (n.onPreimage i) (r.j.le w₀) q₀
  refine (on_axis s e u r).from_local h _ n g v₀ (homOfLE j) w₀ q₀ ?_ ?_ z₀
  · intro t
    exact congrArg (ramify K s.nz) (RingHom.congr_fun δ t)
  intro t
  exact (read_axis s e v₀ a t).symm.trans
    (congrArg (PowerSeries.expand m s.nz) (RingHom.congr_fun α (i.app V t)))
end

end
end EPI.FastChain.Coarse
