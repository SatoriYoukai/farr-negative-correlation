import Farr.Basic

noncomputable section
open Finset
namespace Farr

lemma prob_nonneg (E : Set Painting) : 0 ≤ prob E := by
  unfold prob
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma prob_mono {E F : Set Painting} (h : E ⊆ F) : prob E ≤ prob F := by
  unfold prob
  rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard h)) (Nat.cast_nonneg _)

lemma prob_union {ι : Type} [Fintype ι] (E : ι → Set Painting) :
    prob (⋃ i, E i) ≤ ∑ i, prob (E i) := by
  simp only [prob, Set.fintypeCard_eq_ncard, ← Finset.sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Set.ncard_iUnion_le_of_fintype E)) (Nat.cast_nonneg _)

lemma enumerate {k : ℕ} {D : Finset Color} (h : D.card = k) :
    ∃ e : Fin k → Color, Function.Injective e ∧ univ.image e = D := by
  let f := (Finset.equivFinOfCardEq h).symm
  refine ⟨fun i => (f i).val, Subtype.val_injective.comp f.injective, ?_⟩
  ext c
  constructor
  · intro hmem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
    exact (f i).property
  · intro hc
    obtain ⟨i, hi⟩ := f.surjective ⟨c, hc⟩
    exact Finset.mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩

lemma four_card : (Fintype.card (Fin 4 → Plan) : ℝ) ≤ Real.exp 164 := by
  classical
  calc
    _ ≤ (2 : ℝ)^164 := by
      norm_num [Plan, S, C, Fintype.card_fun, Fintype.card_sum, Fintype.card_prod]
    _ ≤ Real.exp 1 ^ 164 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 164
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

lemma good_union (G : SimpleGraph V) (D E : Finset Color) :
    good G (D ∪ E) = good G D ∩ good G E := by
  ext σ
  simp only [good, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_union]
  exact ⟨fun h => ⟨fun j hj => h j (.inl hj), fun j hj => h j (.inr hj)⟩,
    fun h j hj => hj.elim (h.1 j) (h.2 j)⟩

lemma conditional_gap {a b c d : ℝ} (hd : 0 < d) (h : b*c < a*d) :
    b/d * (c/d) < a/d := by
  rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos hd hd) hd]
  convert mul_lt_mul_of_pos_right h hd using 1
  ring

/-- A missing selector alone costs more than the required excess. -/
lemma extra_generic (h : ∀ s : Fin 4 → S, 56 ≤ extra (fun i => Sum.inl (s i)))
    (P : Fin 4 → Plan) : 56 ≤ extra P := by
  by_cases hall : ∀ i, ∃ s, P i = Sum.inl s
  · choose s hs using hall
    rw [show P = fun i => Sum.inl (s i) from funext hs]
    exact h s
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  have hpen : penalty (P i) = 210 := by
    cases hp : P i with
    | inl s => exact (hi s hp).elim
    | inr _ => rfl
  have hle : penalty (P i) ≤ ∑ j, penalty (P j) := by
    apply Finset.single_le_sum _ (mem_univ i)
    intro j _
    rcases P j with (a | b) | f <;> norm_num [penalty]
  have hn : 0 ≤ normSq P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold extra
  linarith

end Farr
