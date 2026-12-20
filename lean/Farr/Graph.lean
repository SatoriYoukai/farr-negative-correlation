import Farr.Basic

namespace Farr

/-- Selectors form a clique. Each one excludes the opposite sign at every
coordinate. The only edges between signed vertices are matching pairs. -/
def partEdge : Part → Part → Prop
  | .inl s, .inl t => s ≠ t
  | .inl s, .inr (c,b) => b ≠ sign s c
  | .inr (c,b), .inl s => b ≠ sign s c
  | .inr (c,b), .inr (d,e) => c = d ∧ b ≠ e

private def skeleton : SimpleGraph Part where
  Adj := partEdge
  symm := ⟨by
    rintro (s | ⟨c,b⟩) (t | ⟨d,e⟩) h
    · change s ≠ t at h
      exact Ne.symm h
    · exact h
    · exact h
    · change c = d ∧ b ≠ e at h
      exact ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨by
    rintro (s | ⟨c,b⟩) h
    · change s ≠ s at h
      exact h rfl
    · change c = c ∧ b ≠ b at h
      exact h.2 rfl⟩

/-- Vertices within a part are twins with no internal edges. -/
def graph : SimpleGraph V where
  Adj x y := partEdge x.1 y.1
  symm := ⟨by
    intro x y h
    exact (show skeleton.Adj y.1 x.1 from (show skeleton.Adj x.1 y.1 from h).symm)⟩
  loopless := ⟨fun x => skeleton.loopless.irrefl x.1⟩

theorem permits_indep (p : Plan) (x y : Part)
    (hx : permits p x) (hy : permits p y) : ¬ partEdge x y := by
  rcases x with s | ⟨c,b⟩ <;> rcases y with t | ⟨d,e⟩
  · change p = .inl s at hx
    change p = .inl t at hy
    exact fun h => h (Sum.inl.inj (hx.symm.trans hy))
  · change p = .inl s at hx
    subst p
    change sign s d = e at hy
    exact fun h => h hy.symm
  · change p = .inl t at hy
    subst p
    change sign t c = b at hx
    exact fun h => h hx.symm
  · change bits p c = b at hx
    change bits p d = e at hy
    change ¬ (c = d ∧ b ≠ e)
    rintro ⟨rfl, hne⟩
    exact hne (hx.symm.trans hy)

/-- A selector forces all signs. In its absence we take the true endpoint
exactly at coordinates where it actually occurs. -/
theorem part_cover (P : Part → Prop)
    (h : ∀ x y, P x → P y → ¬ partEdge x y) :
    ∃ p : Plan, ∀ v, P v → permits p v := by
  classical
  by_cases hs : ∃ s, P (.inl s)
  · obtain ⟨s, hs⟩ := hs
    refine ⟨.inl s, ?_⟩
    rintro (t | ⟨c,b⟩) hv
    · change (Sum.inl s : Plan) = .inl t
      have hst : s = t := by
        by_contra hn
        exact h _ _ hs hv hn
      rw [hst]
    · change sign s c = b
      by_contra hn
      exact h _ _ hv hs (Ne.symm hn)
  · refine ⟨.inr (fun c => decide (P (.inr (c,true)))), ?_⟩
    rintro (s | ⟨c,b⟩) hv
    · exact (hs ⟨s,hv⟩).elim
    · change decide (P (.inr (c,true))) = b
      cases b with
      | false =>
        have hn : ¬ P (.inr (c,true)) := fun ht => h _ _ hv ht ⟨rfl, by decide⟩
        simp [hn]
      | true => simp [hv]

private theorem color_cover (σ : Painting) (j : Color)
    (h : ∀ v w : V, σ v = j → σ w = j → ¬ graph.Adj v w) :
    ∃ p : Plan, ∀ v : V, σ v = j → permits p v.1 := by
  let P : Part → Prop := fun u => ∃ a : Fin (size u), σ ⟨u,a⟩ = j
  have hind : ∀ x y, P x → P y → ¬ partEdge x y := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact h ⟨x,a⟩ ⟨y,b⟩ ha hb
  obtain ⟨p, hp⟩ := part_cover P hind
  exact ⟨p, fun v hv => hp v.1 ⟨v.2,hv⟩⟩

/-- Exact cover, including empty color classes and repeated entries of e. -/
theorem cover {k : ℕ} (e : Fin k → Color) :
    good graph (Finset.univ.image e) = ⋃ P : Fin k → Plan, box e P := by
  apply Set.ext
  intro σ
  constructor
  · intro h
    change ∀ j ∈ Finset.univ.image e, ∀ v w : V, σ v = j → σ w = j → ¬ graph.Adj v w at h
    have hc := fun i : Fin k =>
      color_cover σ (e i) (h (e i) (Finset.mem_image_of_mem e (Finset.mem_univ i)))
    choose P hP using hc
    exact Set.mem_iUnion.mpr ⟨P, fun v i hv => hP i v hv⟩
  · intro h
    obtain ⟨P, hP⟩ := Set.mem_iUnion.mp h
    change ∀ v : V, ∀ i : Fin k, σ v = e i → permits (P i) v.1 at hP
    intro j hj v w hv hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact permits_indep (P i) v.1 w.1 (hP v i hv) (hP w i hw)

end Farr
