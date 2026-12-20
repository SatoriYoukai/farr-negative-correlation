import Mathlib

noncomputable section
open Finset
namespace Farr

abbrev S := Fin 3 ⊕ Fin 5
abbrev C := Fin 4 × Fin 10
abbrev Part := S ⊕ (C × Bool)
abbrev Plan := S ⊕ (C → Bool)
abbrev Color := Fin 1000000

def pair (b : Fin 10) : Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)] b

def sign (s : S) (c : C) : Bool :=
  match s with
  | .inl i => decide (c.1.val ≠ i.val)
  | .inr i => decide (i ≠ (pair c.2).1 ∧ i ≠ (pair c.2).2)

def bits : Plan → C → Bool
  | .inl s => sign s
  | .inr f => f

def permits (p : Plan) : Part → Prop
  | .inl s => p = .inl s
  | .inr x => bits p x.1 = x.2

def weight : Part → ℕ
  | .inl (.inl _) => 210
  | .inl (.inr _) => 200
  | .inr _ => 1000000

def size (u : Part) : ℕ := weight u * 1000000000
abbrev V := (u : Part) × Fin (size u)
abbrev Painting := V → Color

open scoped Classical in
def prob (E : Set Painting) : ℝ :=
  (Fintype.card E : ℝ) / Fintype.card Painting

def good (G : SimpleGraph V) (D : Finset Color) : Set Painting :=
  {σ | ∀ j ∈ D, ∀ v w : V, σ v = j → σ w = j → ¬ G.Adj v w}

variable {k : ℕ}

def box (e : Fin k → Color) (P : Fin k → Plan) : Set Painting :=
  {σ | ∀ v : V, ∀ i : Fin k, σ v = e i → permits (P i) v.1}

open scoped Classical in
def miss (P : Fin k → Plan) (u : Part) : ℝ :=
  ∑ i, if permits (P i) u then (0 : ℝ) else 1

def volume (P : Fin k → Plan) : ℝ :=
  ∏ u : Part, (1 - miss P u / 1000000) ^ size u

def approxCost (u : Part) (m : ℝ) : ℝ :=
  (weight u : ℝ) * m + (match u with
  | .inl _ => 0
  | .inr _ => m^2 / 2)

def trueCost (u : Part) (m : ℝ) : ℝ :=
  -1000000 * (weight u : ℝ) * Real.log (1 - m / 1000000)

def cost (P : Fin k → Plan) : ℝ := ∑ u, approxCost u (miss P u)

def penalty : Plan → ℝ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 10
  | .inr _ => 210

def valSign (p : Plan) (c : C) : ℝ := if bits p c then 1 else -1

def normSq (P : Fin k → Plan) : ℝ := ∑ c : C, (∑ i, valSign (P i) c)^2

def extra (P : Fin k → Plan) : ℝ := normSq P / 4 + ∑ i, penalty (P i)

def allA (i : Fin 3) : Plan := .inl (.inl i)
def allB (i : Fin 5) : Plan := .inl (.inr i)

end Farr
