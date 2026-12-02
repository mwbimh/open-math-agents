import Mathlib

/-!
# The Turán problem for graphs with given chromatic number

Source: https://mathoverflow.net/questions/145451
Credit: @mwbimh

The question asks for the largest edge count at each prescribed chromatic number.
For its highlighted case of chromatic number r+1 we use the sharp formula in
Tyomkyn and Uzzell, Strong Turán Stability, equation (1) and Theorem 1.1.
For general parameters the finite inclusion-exclusion formula below is a proposed
answer. It uses subsets of vertices and vertex colorings only.
An empty set of feasible edge counts has maximum bottom in the formula.
-/

namespace OMA.S_mo_145451

open Finset

def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun e => e.1 < e.2

/-- All edges of each forbidden clique, listed once per vertex subset. -/
def cliqueMasks (n r : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (univ.powersetCard (r+1)).image fun s : Finset (Fin n) =>
    (pairs n).filter fun e => e.1 ∈ s ∧ e.2 ∈ s

/-- Edge sets that must be absent for a particular coloring to be proper. -/
def colorMasks (n k : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (univ : Finset (Fin n → Fin k)).image fun c =>
    (pairs n).filter fun e => c e.1 = c e.2

/-- Count edge sets of size m with no forbidden clique and no proper k-coloring.
For each intersection of events A requires edges and B prohibits edges. -/
def above (n r k m : ℕ) : ℤ :=
  ∑ A ∈ (cliqueMasks n r).powerset, ∑ B ∈ (colorMasks n k).powerset,
    let included := A.biUnion id
    let excluded := B.biUnion id
    if Disjoint included excluded ∧ included.card ≤ m then
      (-1 : ℤ)^(A.card+B.card) *
        (((pairs n).card-included.card-excluded.card).choose (m-included.card) : ℤ)
    else 0

/-- Number of edges between parts of the balanced complete r-partite graph. -/
def turanSize (n r : ℕ) : ℕ :=
  n.choose 2 - ((n % r) * (n/r+1).choose 2 + (r-n%r) * (n/r).choose 2)

def answer (n r t : ℕ) : WithBot ℕ :=
  if t = r+1 ∧ r+3 ≤ n then
    ((if 2*r+1 ≤ n then turanSize n r - n/r + 1 else turanSize n r - 2 : ℕ) : WithBot ℕ)
  else
    ((range (n.choose 2 + 1)).filter fun m =>
      above n r t m < above n r (t-1) m).max

theorem main : ∀ n r t : ℕ, 2 ≤ r → r+1 ≤ t → ∀ m : ℕ,
    answer n r t = (m : WithBot ℕ) ↔
      IsGreatest {e : ℕ | ∃ G : SimpleGraph (Fin n),
        G.CliqueFree (r+1) ∧ G.chromaticNumber = (t : ℕ∞) ∧ G.edgeSet.ncard = e} m := by
  sorry

end OMA.S_mo_145451

