import Farr.Basic

noncomputable section
open Finset
open scoped Classical
namespace Farr

variable {k : ℕ}

private theorem selector_total :
    (∑ s : S, (weight (.inl s) : ℝ)) = 1630 := by
  rw [Fintype.sum_sum_type]
  norm_num [weight, nsmul_eq_mul]

/-- A colour can save the weight of at most one selector. -/
private theorem selector_one (p : Plan) :
    (∑ s : S, (weight (.inl s) : ℝ) * (if permits p (.inl s) then (0 : ℝ) else 1)) =
      1420 + penalty p := by
  cases p with
  | inr f =>
    calc
      _ = ∑ s : S, (weight (.inl s) : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro s _
        have h : ¬ permits (.inr f) (.inl s) := by
          intro he
          change (Sum.inr f : Plan) = Sum.inl s at he
          cases he
        rw [if_neg h, mul_one]
      _ = _ := by rw [selector_total]; norm_num [penalty]
  | inl s =>
    calc
      _ = ∑ t : S, ((weight (.inl t) : ℝ) -
          (if s = t then (weight (.inl t) : ℝ) else 0)) := by
        refine Finset.sum_congr rfl ?_
        intro t _
        by_cases h : s = t <;> simp [permits, h]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq, selector_total]
        cases s <;> norm_num [weight, penalty]

theorem selector_energy (P : Fin k → Plan) :
    (∑ s : S, approxCost (.inl s) (miss P (.inl s))) =
      1420 * (k : ℝ) + ∑ i, penalty (P i) := by
  simp only [approxCost, add_zero, miss, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [selector_one]
  rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm (k : ℝ)]

/-- At a coordinate every colour misses exactly one of the two endpoints. -/
private theorem endpoint_add (P : Fin k → Plan) (c : C) :
    miss P (.inr (c, true)) + miss P (.inr (c, false)) = (k : ℝ) := by
  unfold miss
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin k, (1 : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      cases h : bits (P i) c <;> simp [permits, h]
    _ = _ := by simp

private theorem endpoint_sub (P : Fin k → Plan) (c : C) :
    miss P (.inr (c, false)) - miss P (.inr (c, true)) =
      ∑ i, valSign (P i) c := by
  unfold miss
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  cases h : bits (P i) c <;> simp [permits, valSign, h]

private theorem endpoint_pair (P : Fin k → Plan) (c : C) :
    (∑ b : Bool, approxCost (.inr (c, b)) (miss P (.inr (c, b)))) =
      (1000000 * (k : ℝ) + (k : ℝ)^2 / 4) + (∑ i, valSign (P i) c)^2 / 4 := by
  rw [Fintype.sum_bool, ← endpoint_add P c, ← endpoint_sub P c]
  simp only [approxCost, weight, Nat.cast_ofNat]
  ring

theorem endpoint_energy (P : Fin k → Plan) :
    (∑ u : C × Bool, approxCost (.inr u) (miss P (.inr u))) =
      40000000 * (k : ℝ) + 10 * (k : ℝ)^2 + normSq P / 4 := by
  rw [Fintype.sum_prod_type]
  simp_rw [endpoint_pair]
  have hc : Fintype.card C = 40 := by norm_num [C]
  unfold normSq
  rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, hc, nsmul_eq_mul,
    ← Finset.sum_div]
  push_cast
  ring

/-- Exact decomposition of the quadratic approximation for every plan system. -/
theorem energy_eq (P : Fin k → Plan) :
    cost P = 40000000 * (k : ℝ) + 1420 * k + 10 * (k : ℝ)^2 + extra P := by
  unfold cost extra
  rw [Fintype.sum_sum_type, selector_energy, endpoint_energy]
  ring

end Farr
