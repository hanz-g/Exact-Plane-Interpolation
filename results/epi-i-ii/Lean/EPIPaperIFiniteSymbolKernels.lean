import EPIPaperITwoConsecutiveKernels

/-! One-sided tests using only finite rows. At weight w the space of
allowed symbols is the quotient of two subspaces of the truncated
Hasse kernel. Its dimension is obtained by subtracting two nullities. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals

theorem columns_congr {z : CoeffCol D → PowerSeries K} (w : ℕ) (x : coeffRing K) (q : ℕ) :
    planeRows K D w (packRows K D w z) - planeColumn K D z ∈
      initialWeightIdeal x (tau K) q (w+1) :=
  (same_order (rows_split (packRows K D w z))).2 x q

def testRows (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (x y : coeffRing K) (q p a c w : ℕ) : Submodule K (Rows K D w) :=
  jetSpace D b w ⊓
    ((allowed x y (tau K) q p a c w).restrictScalars K).comap (planeRows K D w)

def highRows (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (x : coeffRing K) (q w : ℕ) : Submodule K (Rows K D w) :=
  jetSpace D b w ⊓
    ((initialWeightIdeal x (tau K) q (w+1)).restrictScalars K).comap (planeRows K D w)

theorem symbol_read (z : CoeffCol D → PowerSeries K) (x : coeffRing K) (q w : ℕ) :
    symbolMap x q w (planeRows K D w (packRows K D w z)) =
      symbolMap x q w (planeColumn K D z) := by
  rw [← sub_eq_zero,← map_sub,symbolMap,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact columns_congr w x q

theorem restored_mem_iff (z : CoeffCol D → PowerSeries K) :
    planeRows K D w (packRows K D w z) ∈ allowed x y (tau K) q p a c w ↔
      planeColumn K D z ∈ allowed x y (tau K) q p a c w := by
  have m : planeRows K D w (packRows K D w z) - planeColumn K D z ∈
      allowed x y (tau K) q p a c w :=
    Submodule.mem_sup_left (columns_congr w x q)
  constructor
  · intro h
    simpa only [sub_sub_cancel] using Ideal.sub_mem _ h m
  · intro h
    simpa only [sub_add_cancel] using Ideal.add_mem _ m h

theorem symbols_eq_map (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (x y : coeffRing K) (q p a c w : ℕ) :
    symbols D b x y q p a c w =
      (testRows D b x y q p a c w).map ((symbolMap x q w).comp (planeRows K D w)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨z,rfl,hz⟩,m,rfl⟩
    refine ⟨packRows K D w z,⟨⟨z,hz,rfl⟩,(restored_mem_iff z).mpr m⟩,?_⟩
    exact symbol_read z x q w
  · rintro _ ⟨m,⟨⟨z,hz,rfl⟩,l⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨planeColumn K D z,⟨z,rfl,hz⟩,(restored_mem_iff z).mp l,?_⟩
    exact (symbol_read z x q w).symm

instance symbols_fd (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (x y : coeffRing K) (q p a c w : ℕ) :
    FiniteDimensional K (symbols D b x y q p a c w) := by
  rw [symbols_eq_map]
  infer_instance

theorem symbol_nullities (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (x y : coeffRing K) (q p a c w : ℕ) :
    finrank K (symbols D b x y q p a c w) + finrank K (highRows D b x q w) =
      finrank K (testRows D b x y q p a c w) := by
  let F := (symbolMap x q w).comp (planeRows K D w)
  have h : testRows D b x y q p a c w ⊓ LinearMap.ker F = highRows D b x q w := by
    ext m
    have z : m ∈ LinearMap.ker F ↔
        planeRows K D w m ∈ initialWeightIdeal x (tau K) q (w+1) := by
      rw [LinearMap.mem_ker]
      change symbolMap x q w (planeRows K D w m) = 0 ↔ _
      rw [symbolMap,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      rfl
    constructor
    · rintro ⟨⟨a,_⟩,c⟩
      exact ⟨a,z.mp c⟩
    · rintro ⟨a,e⟩
      exact ⟨⟨a,Submodule.mem_sup_left e⟩,z.mpr e⟩
  rw [symbols_eq_map, ← h]
  exact BiranII.image_kernel F _

theorem symbol_test (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (x y : coeffRing K) (q p a c w : ℕ) :
    symbols D b x y q p a c w = ⊥ ↔
      finrank K (highRows D b x q w) = finrank K (testRows D b x y q p a c w) := by
  rw [← Submodule.finrank_eq_zero]
  have h := symbol_nullities D b x y q p a c w
  omega

end
end EPI.Incidence.Coble.TwoWeights
