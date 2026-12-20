import Farr.Basic

/-!
The Gram calculation is over the integers. With four selectors, each penalty
can be distributed equally among its three incident pairs. After this step
the five B selectors can be merged for the lower bound.
-/

noncomputable section
open Finset
namespace Farr

private def entryZ (s : S) (c : C) : ℤ := if sign s c then 1 else -1

def gram : S → S → ℤ
  | .inl i, .inl j => if i = j then 40 else 0
  | .inr i, .inr j => if i = j then 40 else -8
  | _, _ => 4

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem gram_table : ∀ x y : S, (∑ c : C, entryZ x c * entryZ y c) = gram x y := by
  decide +kernel

theorem gram_real (x y : S) :
    (∑ c : C, valSign (.inl x) c * valSign (.inl y) c) = (gram x y : ℝ) := by
  have h (s : S) (c : C) : valSign (.inl s) c = (entryZ s c : ℝ) := by
    change (if sign s c then (1 : ℝ) else -1) = (entryZ s c : ℝ)
    unfold entryZ
    split <;> norm_num
  rw [← gram_table x y]
  simp only [Int.cast_sum, Int.cast_mul, h]

private def penaltyZ : S → ℤ
  | .inl _ => 0
  | .inr _ => 10

private def energyZ {k : ℕ} (s : Fin k → S) : ℤ :=
  (∑ i, ∑ j, gram (s i) (s j)) + 4 * ∑ i, penaltyZ (s i)

private theorem extra_eq_energy {k : ℕ} (s : Fin k → S) :
    extra (fun i => .inl (s i)) = (energyZ s : ℝ) / 4 := by
  have hn : normSq (fun i => .inl (s i)) =
      ∑ i, ∑ j, (gram (s i) (s j) : ℝ) := by
    unfold normSq
    simp only [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => gram_real (s i) (s j)
  have hp (x : S) : penalty (.inl x) = (penaltyZ x : ℝ) := by
    cases x <;> norm_num [penalty, penaltyZ]
  unfold extra energyZ
  rw [hn]
  simp only [hp, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
  ring

theorem extra_A : extra allA = 30 := by
  have hz : energyZ (fun i : Fin 3 => .inl i) = 120 := by decide +kernel
  change extra (fun i : Fin 3 => .inl (.inl i)) = 30
  rw [extra_eq_energy (fun i : Fin 3 => .inl i), hz]
  norm_num

theorem extra_B : extra allB = 60 := by
  have hz : energyZ (fun i : Fin 5 => .inr i) = 240 := by decide +kernel
  change extra (fun i : Fin 5 => .inl (.inr i)) = 60
  rw [extra_eq_energy (fun i : Fin 5 => .inr i), hz]
  norm_num

private def category : S → Fin 4
  | .inl i => i.castSucc
  | .inr _ => 3

-- Scores for an unordered pair: AA (distinct) 0, AA (equal) 6, AB 2, BB 1.
private def score (a b : Fin 4) : ℤ :=
  if a = 3 then (if b = 3 then 1 else 2)
  else if b = 3 then 2 else if a = b then 6 else 0

private theorem score_le : ∀ x y : S,
    32 * score (category x) (category y) ≤
      3 * (gram x y + gram y x) + 4 * (penaltyZ x + penaltyZ y) := by
  decide +kernel

-- If all four selectors are A, a repetition is forced.
-- Otherwise the mixed and BB pairs alone suffice.
set_option maxHeartbeats 1000000 in
private theorem score_four : ∀ a b c d : Fin 4,
    6 ≤ score a b + score a c + score a d + score b c + score b d + score c d := by
  decide +kernel

private theorem energy_four (s : Fin 4 → S) : 224 ≤ energyZ s := by
  have diag (x : S) : gram x x = 40 := by cases x <;> simp [gram]
  unfold energyZ
  simp only [Fin.sum_univ_four, diag]
  linarith only [score_four (category (s 0)) (category (s 1)) (category (s 2)) (category (s 3)),
    score_le (s 0) (s 1), score_le (s 0) (s 2), score_le (s 0) (s 3),
    score_le (s 1) (s 2), score_le (s 1) (s 3), score_le (s 2) (s 3)]

theorem extra_four (s : Fin 4 → S) : 56 ≤ extra (fun i => Sum.inl (s i)) := by
  have h : (224 : ℝ) ≤ (energyZ s : ℝ) := by exact_mod_cast energy_four s
  rw [extra_eq_energy]
  linarith

end Farr
