import Farr.Basic

noncomputable section
open Finset
namespace Farr

private theorem color_card_real : (Fintype.card Color : ℝ) = 1000000 := by
  norm_num [Color]

/-- Uniform counting on paintings gives independent uniform draws at the vertices. -/
theorem prob_product (B : V → Finset Color) :
    prob {σ | ∀ v, σ v ∈ B v} = ∏ v, (((B v).card : ℝ) / 1000000) := by
  classical
  have hcard (E : Set Painting) (h : ∀ σ : Painting, σ ∈ Fintype.piFinset B ↔ σ ∈ E) :
      Fintype.card E = (Fintype.piFinset B).card :=
    Fintype.card_of_subtype (p := fun σ : Painting => σ ∈ E) _ h
  have hden : (Fintype.card Painting : ℝ) = ∏ _v : V, (1000000 : ℝ) := by
    rw [Fintype.card_fun, Nat.cast_pow, color_card_real, Finset.prod_const, Finset.card_univ]
  unfold prob
  rw [hcard {σ | ∀ v, σ v ∈ B v} (fun _ => Fintype.mem_piFinset), Fintype.card_piFinset,
    Nat.cast_prod, hden, Finset.prod_div_distrib]

variable {k : ℕ} {e : Fin k → Color}

open scoped Classical in
private def excluded (he : Function.Injective e) (P : Fin k → Plan) (u : Part) :
    Finset Color :=
  (univ.filter fun i => ¬ permits (P i) u).map ⟨e, he⟩

private theorem excluded_card (he : Function.Injective e) (P : Fin k → Plan) (u : Part) :
    ((excluded he P u).card : ℝ) = miss P u := by
  classical
  unfold excluded miss
  rw [Finset.card_map, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : permits (P i) u <;> simp [h]

/-- The allowed colours form a Cartesian product indexed by the vertices.
Injectivity makes the number excluded at each vertex exactly its part's miss count. -/
theorem prob_box (he : Function.Injective e) (P : Fin k → Plan) :
    prob (box e P) = volume P := by
  classical
  let allowed : V → Finset Color := fun v => (excluded he P v.1)ᶜ
  have hs : {σ : Painting | ∀ v, σ v ∈ allowed v} = box e P := by
    ext σ
    simp only [allowed, Finset.mem_compl, excluded, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, box, Set.mem_ofPred_eq]
    constructor
    · intro h v i hi
      by_contra hn
      exact h v ⟨i, hn, hi.symm⟩
    · intro h v hv
      obtain ⟨i, hn, hi⟩ := hv
      exact hn (h v i hi.symm)
  have hfactor (v : V) :
      ((allowed v).card : ℝ) / 1000000 = 1 - miss P v.1 / 1000000 := by
    dsimp only [allowed]
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _), color_card_real, excluded_card,
      sub_div, div_self (by norm_num : (1000000 : ℝ) ≠ 0)]
  rw [← hs, prob_product, volume]
  simp only [hfactor]
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Farr
