import EPIPaperICommonCoarseTransformCompletedNode
import EPIPaperICommonCoarseReadOnClosedFibre

/-! I, §7.5. The true transition factors, their eigencharacters and the exact cleared-vector test on the chosen overlap. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. The actual transition factor, including its unspecified unit, has the character of the column. -/
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
    {f : formalRing (X.presheaf.stalk x) →+* SpecialChart K}
    {p q : formalRing (X.presheaf.stalk x)} {m j : ℕ} {ξ : K}
    (s : Uniformization (localBase π x) f p q m) (h : IsPrimitiveRoot ξ m)
    {a b : ℤ}
attribute [local instance] weightModule

open Pole Overlap
variable {i : Y ⟶ X} {T : Y.Opens} {s h} {d e : ℤ}
namespace Branch
variable (u : Branch i T U s) (h : IsPrimitiveRoot ξ m)

def Fixed : Prop :=
  ∀ z, rotate (cycle_ne h s.nz u.side) (u.γ z) = u.γ z

theorem read_character (l : Chart s h M a) (z : Γ(M,U)) :
    rotate (cycle_ne h s.nz u.side) (u.read l z) =
      lc K (ξ ^ residue m a) * u.read l z :=
  rotate_weight h s.nz u.side
    (Descent.restrict s h _ (l (germHat M _ u.point z)))

variable {u h} {l : Chart s h M a} {v : OnFibre i M T} {w : LaurentSeries K}

theorem Compares.character [IsClosedImmersion i] [M.IsQuasicoherent]
    (g : u.Compares v l w) (z : u.Fixed h) :
    rotate (cycle_ne h s.nz u.side) w = lc K (ξ ^ residue m a) * w := by
  obtain ⟨x,hx⟩ := u.nonzero v
  apply mul_right_cancel₀ hx
  have t := u.read_character h l x
  rw [g x,map_mul,show rotate (cycle_ne h s.nz u.side) (u.ordinary v x) =
    u.ordinary v x from z _,← mul_assoc] at t
  exact t

end Branch
end

section
/-! I, §7.5. The actual principal overlap reads only invariant functions, even after localization. -/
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

theorem on_axis_fixed {ξ : K} (h : IsPrimitiveRoot ξ m)
    (e : c.e = t.equiv) (u : IsAffineOpen U) :
    (on_axis s e u r).Fixed h := by
  intro z
  exact rotate_ramify (cycle_ne h s.nz a) (cycle_pow h a) s.nz (r.γ z)
end

section
/-! I, §7.5. Retain the chosen unit in each transition when evaluating cleared ordinary basis vectors. -/
open IsLocalRing Specialization Plumbing Descent EPI.Incidence.Coble.TwistedNode
variable {K : Type u} [Field K] {m : ℕ} {ξ : K} {ι : Type}
attribute [local instance] weightModule
open FirstRank (CompletedNode)
variable {k : ℕ} (i : Y ⟶ X) {π : X ⟶ Spec (.of (PowerSeries K))} {b : Y ⟶ Spec (.of K)}
  [IsClosedImmersion i] {y : Y}
  (M : X.Modules) (F : Fin (k+1) → X.Modules)
  {p q : formalRing (X.presheaf.stalk (i y))}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  (t : Completion.PairedAt y v w) (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  (h : IsPrimitiveRoot ξ m) (c : Fin (k+1) → ℤ)
open CategoryTheory.Limits Overlap
variable {M F} (a : IsoOn M (∏ᶜ F) U) {l : ∀ j, Chart s h (F j) (c j)}
variable {i h t s a c} (d : ColumnRead i M F t s h c a l)
    {T J : Y.Opens} (B : ∀ j, OnFibre i (F j) T)
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink)

theorem ColumnRead.section_formula (r : Branch i T U s)
    {w : Fin (k+1) → LaurentSeries K} (o : ∀ j, r.Compares (B j) (l j) (w j))
    (z : Γ((Scheme.Modules.pullback i).obj M,i ⁻¹ᵁ U)) (j : Fin (k+1)) :
    seriesIn K (d.node.atEnd (N:=i ⁻¹ᵁ U) d.point r.side j z) =
      w j * r.γ (farRow B a r.near r.far (shrink _ (homOfLE r.far) z) j) := by
  obtain ⟨f,hf⟩ := d.handle z r.side
  rw [(hf j).2,farRow_lift B a r.near r.far z j (f j) (hf j).1]
  exact o j (f j)

theorem ColumnRead.cleared_formula (r : Branch i T U s)
    {w : Fin (k+1) → LaurentSeries K} (o : ∀ j, r.Compares (B j) (l j) (w j))
    (z : Γ((Scheme.Modules.pullback i).obj M,i ⁻¹ᵁ U))
    (f : Γ((Scheme.Modules.pullback i).obj M,T)) (c : Γ(Y,r.W))
    (e : shrink _ (homOfLE r.far) z = c • shrink _ (homOfLE r.near) f) (j : Fin (k+1)) :
    seriesIn K (d.node.atEnd (N:=i ⁻¹ᵁ U) d.point r.side j z) =
      r.γ c * (w j * r.γ (farRow B a r.near r.far (shrink _ (homOfLE r.near) f) j)) := by
  rw [d.section_formula B r o z j,e]
  erw [farRow_smul B a r.near r.far (shrink _ (homOfLE r.near) f) j c,map_mul,mul_left_comm]
end

section
/-! I, §7.5. From a diagonal Laurent comparison to actual coefficients for the rank test. -/
open Pole FirstRank
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink baseMap)
variable {K : Type u} [Field K] {d : ℕ} {O N W : X.Opens} {x : X}
  {c : CompletedNode K M x d} {h : x ∈ N} {b : Fin 2}
  {j : W ⟶ O} {k : W ⟶ N} {F : LineCover.Frame M O (Fin (d+1))}
  {l : ℕ → ℤ}

theorem clear_signed {l : ℤ} {p q : PowerSeries K}
    (e : seriesIn K p = seriesIn K q * seriesIn K PowerSeries.X ^ l) :
    PowerSeries.X ^ (-l).toNat * p = PowerSeries.X ^ l.toNat * q := by
  apply seriesIn_injective K
  rw [map_mul,map_mul,map_pow,map_pow,e,mul_left_comm,mul_comm _ (seriesIn K q),
    ← zpow_natCast (seriesIn K PowerSeries.X),← zpow_natCast (seriesIn K PowerSeries.X),
    ← zpow_add₀ variable_ne_zero]
  congr 2
  omega

/-- Only the chosen principal overlap is used. The common denominator
for each column is provided by quasi-coherence. -/
theorem from_laurent [M.IsQuasicoherent]
    (n : IsAffineOpen N) (a : Γ(X,N)) (e : W = X.basicOpen a) (u : c.branch h b a ≠ 0)
    (p : Equiv.Perm (Fin (d+1)))
    (r : ∀ (i : Fin (d+1)) (w : Γ(X,N)) (t : Γ(M,N)),
      shrink M k t = baseMap k w • shrink M j (F i) →
      ∀ s, seriesIn K (c.atEnd h b (p s) t) =
        seriesIn K (c.branch h b w) * (if i = s then seriesIn K PowerSeries.X ^ l s.val else 0)) :
    Coefficients c h b j k F l := by
  refine ⟨p,fun i => ?_⟩
  obtain ⟨q,t,ht⟩ := Coordinate.clear_vector n a k e (shrink M j (F i))
  refine ⟨a^q,t,by rw [map_pow]; exact pow_ne_zero q u,ht,fun s => clear_signed ?_⟩
  rw [r i _ t ht]
  split <;> simp
end

end
end EPI.FastChain.Coarse
