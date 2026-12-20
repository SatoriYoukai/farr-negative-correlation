import Farr.Basic

noncomputable section
open Finset
open scoped BigOperators

namespace Farr

private theorem miss_bounds {k : ℕ} (hk : k ≤ 5) (P : Fin k → Plan) (u : Part) :
    0 ≤ miss P u ∧ miss P u ≤ 5 := by
  classical
  constructor
  · unfold miss
    exact Finset.sum_nonneg fun i _ => by split <;> norm_num
  · calc
      miss P u ≤ ∑ _i : Fin k, (1 : ℝ) := by
        unfold miss
        exact Finset.sum_le_sum fun i _ => by split <;> norm_num
      _ = (k : ℝ) := by simp
      _ ≤ 5 := by exact_mod_cast hk

private theorem volume_eq_exp {k : ℕ} (hk : k ≤ 5) (P : Fin k → Plan) :
    volume P = Real.exp (-1000 * ∑ u : Part, trueCost u (miss P u)) := by
  unfold volume
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun u _ => ?_
  have hpos : 0 < 1 - miss P u / 1000000 := by
    linarith only [(miss_bounds hk P u).2]
  have hscale :
      (size u : ℝ) * Real.log (1 - miss P u / 1000000) =
        -1000 * trueCost u (miss P u) := by
    unfold size trueCost
    push_cast
    ring
  rw [← hscale, Real.exp_nat_mul _ (size u), Real.exp_log hpos]

/-- A per-part loss error of at most `1 / 200` gives total error at most `44 / 100`. -/
theorem volume_bounds
    (h : ∀ (u : Part) (m : ℝ), 0 ≤ m → m ≤ 5 →
      approxCost u m ≤ trueCost u m ∧ trueCost u m ≤ approxCost u m + 1 / 200)
    {k : ℕ} (hk : k ≤ 5) (P : Fin k → Plan) :
    Real.exp (-1000 * (cost P + 44 / 100)) ≤ volume P ∧
      volume P ≤ Real.exp (-1000 * cost P) := by
  have hpart (u : Part) :
      approxCost u (miss P u) ≤ trueCost u (miss P u) ∧
        trueCost u (miss P u) ≤ approxCost u (miss P u) + 1 / 200 :=
    h u (miss P u) (miss_bounds hk P u).1 (miss_bounds hk P u).2
  have hcard : Fintype.card Part = 88 := by
    norm_num [Part, S, C, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin]
  have herror : (∑ _u : Part, (1 / 200 : ℝ)) = 44 / 100 := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    norm_num
  have hlo : cost P ≤ ∑ u : Part, trueCost u (miss P u) := by
    unfold cost
    exact Finset.sum_le_sum fun u _ => (hpart u).1
  have hhi : (∑ u : Part, trueCost u (miss P u)) ≤ cost P + 44 / 100 := by
    calc
      (∑ u : Part, trueCost u (miss P u)) ≤
          ∑ u : Part, (approxCost u (miss P u) + 1 / 200) :=
        Finset.sum_le_sum fun u _ => (hpart u).2
      _ = cost P + 44 / 100 := by rw [Finset.sum_add_distrib, herror, cost]
  rw [volume_eq_exp hk P]
  exact ⟨Real.exp_le_exp.mpr (by linarith only [hhi]),
    Real.exp_le_exp.mpr (by linarith only [hlo])⟩

end Farr
