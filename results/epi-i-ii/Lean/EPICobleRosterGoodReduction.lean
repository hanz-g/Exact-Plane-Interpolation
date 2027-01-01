import EPI.RosterAlgebraic
import EPI.RankLocus
/-! Good reduction on the actual algebraic subring of the original 1021-adic roster. A nonzero
residual denominator lifts to a unit already inside O, not merely an inverse in the
characteristic-zero field. Exact rank comparison uses the general minor theorem. -/
noncomputable section
namespace EPI.Roster
open EPIPaperISexticProj
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨PaperIFiveSextic.prime1021⟩

theorem unit_of_reduce_ne_zero (z : O) (hz : reduce z≠0) : IsUnit z := by
  have hR : IsUnit (z : R) := by
    by_contra hn
    have hm : (z : R)∈IsLocalRing.maximalIdeal R :=
      (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hn)
    rw [←PadicInt.ker_toZMod] at hm
    exact hz (RingHom.mem_ker.mp hm)
  obtain ⟨u,hu⟩ := hR
  have hInv : inc (↑u⁻¹ : R)=(inc (z:R))⁻¹ := by
    rw [←hu]
    exact map_units_inv inc u
  have hAlg : IsAlgebraic ℚ (inc (↑u⁻¹ : R)) := by
    rw [hInv]
    exact (mem_O.mp z.property).inv
  let z' : O := ⟨(↑u⁻¹:R),mem_O.mpr hAlg⟩
  refine ⟨Units.mkOfMulEqOne z z' ?_,rfl⟩
  apply Subtype.ext
  change (z:R)*(↑u⁻¹:R)=1
  rw [←hu]
  exact u.val_inv

def unitFromNonzeroReduction (z : O) (hz : reduce z≠0) : Oˣ :=
  (unit_of_reduce_ne_zero z hz).unit

theorem unitFromNonzeroReduction_val (z : O) (hz : reduce z≠0) :
    (unitFromNonzeroReduction z hz : O)=z :=
  (unit_of_reduce_ne_zero z hz).unit_spec

theorem map_unitFromNonzeroReduction_zpow {K : Type*} [Field K] (f : O→+* K)
    (z : O) (hz : reduce z≠0) (n : ℤ) :
    f (↑((unitFromNonzeroReduction z hz)^n) : O)=(f z)^n := by
  change ((f : O→* K).comp (Units.coeHom O)) ((unitFromNonzeroReduction z hz)^n)=_
  rw [map_zpow,MonoidHom.comp_apply,Units.coeHom_apply,unitFromNonzeroReduction_val]
  rfl

theorem rank_reduction_le_algebraic_embedding
    {I J K : Type*} [Fintype I] [Fintype J] [Field K] [CharZero K] [IsAlgClosed K]
    (M : Matrix I J O) :
    (M.map reduce).rank≤(M.map (embed K)).rank := by
  let r := (M.map reduce).rank
  obtain ⟨i,j,h⟩ := (EPIShared.MarkedRankOpen.le_rank_iff_minor (r:=r) M reduce).mp le_rfl
  apply (EPIShared.MarkedRankOpen.le_rank_iff_minor (r:=r) M (embed K)).mpr
  refine ⟨i,j,?_⟩
  intro hz
  have hO : (M.submatrix i j).det=0 :=
    (embed_injective K) (hz.trans (map_zero (embed K)).symm)
  exact h (by rw [hO,map_zero])

end EPI.Roster
