import Farr.Graph
import Farr.Count
import Farr.Energy
import Farr.Gram
import Farr.Events
import Farr.Loss
import Farr.Estimate

/-!
A finite counterexample at the uniform endpoint of the competing-urns model.
The sets below use zero-based colour indices. The null symbol has mass zero.
-/

noncomputable section
open Finset
namespace Farr

theorem lower_bound {k : ℕ} {D : Finset Color} (hD : D.card = k)
    (hk : k ≤ 5) (P : Fin k → Plan) :
    Real.exp (-1000 * (cost P + 44 / 100)) ≤ prob (good graph D) := by
  obtain ⟨e, he, rfl⟩ := enumerate hD
  rw [cover]
  exact (volume_bounds trueCost_bounds hk P).1.trans
    ((prob_box he P).ge.trans (prob_mono (Set.subset_iUnion (box e) P)))

theorem upper_four {D : Finset Color} (hD : D.card = 4) :
    prob (good graph D) ≤ Real.exp (164 - 1000 * 160005896) := by
  obtain ⟨e, he, rfl⟩ := enumerate hD
  rw [cover, sub_eq_add_neg, Real.exp_add]
  refine (prob_union (box e)).trans ?_
  calc
    _ ≤ ∑ _P : Fin 4 → Plan, Real.exp (-(1000 * 160005896)) := by
      refine Finset.sum_le_sum fun P _ => ?_
      rw [prob_box he P]
      refine (volume_bounds trueCost_bounds (k := 4) (by decide) P).2.trans ?_
      rw [Real.exp_le_exp, energy_eq]
      push_cast
      linarith only [extra_generic extra_four P]
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right four_card (Real.exp_pos _).le

def I : Finset Color := {3}
def J : Finset Color := {4}
def K : Finset Color := {0, 1, 2}

def givenEvent (E F : Set Painting) : ℝ := prob (E ∩ F) / prob F

theorem reverse_product :
    0 < prob (good graph K) ∧
      prob (good graph (I ∪ K)) * prob (good graph (J ∪ K)) <
        prob (good graph (I ∪ J ∪ K)) * prob (good graph K) := by
  have h3 := lower_bound (k := 3) (D := K) (by decide) (by decide) allA
  have h5 := lower_bound (k := 5) (D := I ∪ J ∪ K) (by decide) (by decide) allB
  have h4i := upper_four (D := I ∪ K) (by decide)
  have h4j := upper_four (D := J ∪ K) (by decide)
  refine ⟨(Real.exp_pos _).trans_le h3, ?_⟩
  refine lt_of_le_of_lt (mul_le_mul h4i h4j (prob_nonneg _) (Real.exp_pos _).le) ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul h5 h3 (Real.exp_pos _).le (prob_nonneg _))
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp, energy_eq, energy_eq, extra_B, extra_A]
  norm_num

/-- The events for the two singletons are strictly positively correlated
conditional on independence of the three other colour classes. -/
theorem counterexample :
    0 < Fintype.card V ∧
    Disjoint I J ∧ Disjoint I K ∧ Disjoint J K ∧
    0 < prob (good graph K) ∧
    givenEvent (good graph I) (good graph K) * givenEvent (good graph J) (good graph K) <
      givenEvent (good graph I ∩ good graph J) (good graph K) := by
  have hv : Nonempty V := ⟨⟨.inl (.inl 0), ⟨0, by decide⟩⟩⟩
  obtain ⟨hpos, h⟩ := reverse_product
  refine ⟨Fintype.card_pos_iff.mpr hv, by decide, by decide, by decide, hpos, ?_⟩
  simp only [good_union] at h
  exact conditional_gap hpos h

end Farr
