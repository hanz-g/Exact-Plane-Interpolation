import EPIEllipticEncodeInterval
import EPIPaperICommonGermFinitePair

/-! Every positive rational speed, including the upper endpoint, on the actual slow curve. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {v : Ten → K × K} {f s : Bin K} {P : Fin 2 → K} {A B D : Div}
variable {ρ : Coord s →ₐ[K] PowerSeries S}

open EPI.Mixed EPI.Elliptic

open BinaryFrame
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
   (i : Function.Injective v) (t : AtTrace (K:=K) (traceIdeal G C.ideal) K)
   (R : G.rows) (D : Div)

variable {i t R D} (b : FrameAt i t R D)
variable {n o : ℕ} {L : Powers} {z : ℚ}
open Disk
open scoped LaurentSeries
variable {k : Type u} [Field k] [CharZero k] [Algebra (LaurentSeries k) S]
    {τ : Torus k D} {l : ℕ → ℤ}
variable {a : ℤ} {c : ℕ} {m w : ℝ}

theorem FrameAt.flat_at (h : 0 < (z:ℝ)) (e : n+o=L.b.toNat)
    (x : level i R D C z.num.toNat z.den L.b.toNat L.a.toNat n) :
    FlatJet n (EPI.Elliptic.rows L.a z o)
      (fromTop (b.rows z.num.toNat z.den L.b.toNat L.a.toNat n x)) := by
  rw [flat_dvd]
  intro j d
  rw [from_quotient _ _ _ _ _ e j d,← quotient_rat h _ _ _ (by omega)]
  exact b.vanish x ⟨n-j,by omega⟩

theorem FrameAt.at_height (h : RangeData D m L.a L.b.toNat z)
    (e : n+o=L.b.toNat)
    (p : EPI.Elliptic.Balanced n (n-2*(EPI.Mixed.numbers D).x) l) (u : 0 < n)
    {d r : ℕ} (i₀ : b.Detects L z n d) (h' : d ≤ r) (j : L.a.toNat ≤ r)
    (q : b.SampleAt S L z n r τ) :
    profileSize i G C D R z.num.toNat z.den L.b.toNat L.a.toNat n ≤
      Module.finrank (LaurentSeries k) (τ.realSpace L.a z n o) := by
  have f₀ := b.finite_bound (L:=L) h.pos.le h.speed
    (b.flat_at h.pos e) p u i₀ h' j q
  rw [Torus.space_eq] at f₀
  exact f₀

end
end EPI.Incidence.Coble.TwoWeights.Branch
