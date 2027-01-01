import EPIEllipticScalarUnitDisc

/-! A finite geometric comparison for each line. A single unramified map is shared across the rows. The choice of approximating theta germ is completely free. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]

open EPI.Elliptic.TateLine
variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F]
    [IsTopologicalRing F] {q p a : Fˣ} {N : ℕ} {s : ℕ → ℤ}
    {x : ℤ}
local notation "X₀" => PowerSeries.X


def LineAtlas.MatchThrough (d : ℕ) (S : Type*) [Field S] [Algebra F S]
    (q p a : Fˣ) (m N : ℕ) : Prop :=
  ∃ φ : PowerSeries K →+* PowerSeries S, X₀ ∣ φ X₀ ∧ φ X₀ ∣ X₀ ∧
    ∃ g r : PowerSeries S, IsUnit g ∧ IsUnit r ∧
      ∀ (i : Fin (m+1)) (x : Γ((scalarLine P M L m i.val).obj,⊤)),
        ∃ y ∈ extendedLine S (germs q p (a⁻¹ * p^i.val) N),
          X₀^d ∣ y - g * (φ (c.read i x) * r^i.val)

theorem LineAtlas.matrix_at {R : ℕ} [QuasiSeparatedSpace X] [T2Space F]
    {S : Type*} [Field S] [Algebra F S]
    (d : I.IsEffectiveCartier) (H : c.Simple) (t : c.MatchThrough R S q p a m N)
    (cut : m+(s m).toNat ≤ R) (hN : N < R)
    (hI : d.toInvertibleSheaf.eulerDegree K = -1)
    (l : ∀ i : Fin (m+1), (scalarLine P M L m i.val).eulerDegree K = N)
    (w : Balanced m ((m:ℤ)-2*x) s) (h : ScalarKernel q p a m N s) :
    Function.Injective (c.matrix m s) := by
  obtain ⟨φ,o,b,g,r,u,v,f⟩ := t
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z k
  have j := (mem_jets _ _ (c.rows m) z).mp (LinearMap.mem_ker.mpr k)
  apply c.rows_injective m
  rw [map_zero]
  apply h.at_cutoff (φ:=φ) (g:=g) (r:=r) w cut o (v.map PowerSeries.constantCoeff).ne_zero _ j
  intro i
  obtain ⟨y,y₁,y₂⟩ := f i (z i)
  refine ⟨y,y₁,y₂,?_⟩
  intro hy
  rw [hy,zero_sub,dvd_neg] at y₂
  have z₀ := c.cutoff d H i (z i) (remove_frame b u v y₂) (by rw [l i,hI,mul_neg_one]; omega)
  change c.read i (z i) = 0
  rw [z₀,map_zero]

def LineAtlas.FiniteMatch (S : Type*) [Field S] [Algebra F S]
    (q p a : Fˣ) (m N : ℕ) : Prop :=
  c.MatchThrough (Scalar.precision m N) S q p a m N

theorem LineAtlas.matrix_finite [QuasiSeparatedSpace X] [T2Space F]
    {S : Type*} [Field S] [Algebra F S]
    (d : I.IsEffectiveCartier) (H : c.Simple) (t : c.FiniteMatch S q p a m N)
    (e : (m:ℤ)-N=x) (hN : 1 < N)
    (hI : d.toInvertibleSheaf.eulerDegree K = -1)
    (l : ∀ i : Fin (m+1), (scalarLine P M L m i.val).eulerDegree K = N)
    (w : Balanced m ((m:ℤ)-2*x) s) (h : ScalarKernel q p a m N s) :
    Function.Injective (c.matrix m s) := by
  apply c.matrix_at d H t _ (precision_lt w e hN).1 hI l w h
  exact (Scalar.top_bound w e).trans (Nat.add_le_add_left (le_max_right _ _) _)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
