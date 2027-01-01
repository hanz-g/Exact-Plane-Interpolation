import EPI.MarkedSliceTen

/-! Identification of the first coefficients of the formal parameters with the actual two obstruction maps. -/
namespace EPI.Incidence.Coble.MarkedSlice
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Germ
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {ρ : A →+* K} {al : K →+* A} {H : Germ.Chart} {k : Ten × Fin 2}
variable {W W' : Variables → A} {Z : Variables → K} {τ : Fin 4 ↪ Ten}
variable {b : Ten → D K × D K} {i : CoeffCol a} {M : Complement K a d}
variable {z : CoeffCol a → D K} {t : Fin d → D K}
variable {S : Columns K} {y₀ : Axes (D K)}

abbrev red (K : Type*) [Field K] := Transverse.residue K
abbrev liftK (K : Type*) [Field K] := TrivSqZeroExt.inlHom K K

theorem dual_thick (K : Type*) [Field K] : Thick (red K) (liftK K) := by
  refine ⟨fun _ => rfl,2,?_⟩
  rw [pow_two]
  apply le_antisymm _ bot_le
  apply Ideal.mul_le.mpr
  intro x a y b
  change x.fst = 0 at a
  change y.fst = 0 at b
  rw [Ideal.mem_bot]
  apply TrivSqZeroExt.ext
  · change x.fst*y.fst = 0
    rw [a,zero_mul]
  change x.fst*y.snd+x.snd*y.fst = 0
  rw [a,b,zero_mul,mul_zero,zero_add]

theorem snd_mulVec (M : Complement K a d) (t : Fin d → D K) (i : TestRow a) :
    ((M.map (liftK K) *ᵥ t) i).snd = (M *ᵥ fun j => (t j).snd) i := by
  rw [mulVec,dotProduct,TrivSqZeroExt.snd_sum]
  apply Finset.sum_congr rfl
  intro j _
  change M i j * (t j).snd + 0 * (t j).fst = _
  rw [zero_mul,add_zero]

theorem Panel.first (h : Panel v a i M) (m : f ∈ sections v a)
    (r : reduceMarks (red K) b = v)
    (g : Resolved b i (M.map (liftK K)) (liftK K (pack _ f i)) z t) :
    differential v a f (velocity b) = classes v M (fun j => (t j).snd) := by
  obtain ⟨u,_⟩ := h.residue (dual_thick K) r (rows_zero m) g
  have l : MvPolynomial.map (red K) (Seam.unpack z) = f := by
    rw [unpack_map,u,unpack_pack (.inr (Nat.lt_succ_of_le (mem_sections.mp m).1))]
  have e : Realize v a f (velocity b) (M *ᵥ fun j => (t j).snd) := by
    refine ⟨_,(dual_degree (Seam.unpack z)).trans (unpack_le z),?_⟩
    funext j
    have k := tests_read b a (Seam.unpack z) j
    change (jetRows a b z j).snd = _ at k
    rw [g.2,snd_mulVec,show reducedSites b = v from r,
      show MvPolynomial.map (Transverse.residue K) (Seam.unpack z) = f from l] at k
    exact k.symm
  exact e.obstruct

end
end EPI.Incidence.Coble.MarkedSlice
