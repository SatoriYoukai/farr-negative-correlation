import Farr.Basic

namespace Farr

/- The first two terms give a lower bound by positivity of the series.
   The uniform tail bound is at most 1/1000 after scaling by 10^12. -/
private theorem log_bounds (x : ℝ) (hx : 0 ≤ x) (hsmall : x ≤ 1 / 200000) :
    x + x ^ 2 / 2 ≤ -Real.log (1 - x) ∧
    -Real.log (1 - x) ≤ x + x ^ 2 / 2 + 1 / 1000000000000000 := by
  have hx1 : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  constructor
  · have hs := Real.hasSum_pow_div_log_of_abs_lt_one hx1
    have hl := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hs
    norm_num [Finset.sum_range_succ] at hl
    exact hl
  · have hu := (abs_le.mp (Real.abs_log_sub_add_sum_range_le hx1 2)).1
    norm_num [Finset.sum_range_succ, abs_of_nonneg hx] at hu
    have hr : x ^ 3 / (1 - x) ≤ 1 / 1000000000000000 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
      have hc := pow_le_pow_left₀ hx hsmall 3
      norm_num at hc
      linarith only [hc, hsmall]
    linarith only [(neg_le_neg hr).trans hu]

/-- Uniform error for one part, with the quadratic correction at endpoints. -/
theorem trueCost_bounds (u : Part) (m : ℝ) (hm : 0 ≤ m) (h5 : m ≤ 5) :
    approxCost u m ≤ trueCost u m ∧ trueCost u m ≤ approxCost u m + 1 / 200 := by
  obtain ⟨hl, hu⟩ := log_bounds (m / 1000000) (by positivity) (by linarith)
  rw [div_pow] at hl hu
  norm_num at hl hu
  have hsq : m ^ 2 ≤ 25 := by
    have hs := pow_le_pow_left₀ hm h5 2
    norm_num at hs
    exact hs
  rcases u with (i | j) | c <;>
    simp only [approxCost, trueCost, weight, Nat.cast_ofNat, add_zero] <;>
    constructor <;> linarith only [hl, hu, hsq, sq_nonneg m]

end Farr
