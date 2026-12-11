module

public import Mathlib

/-!
# Graffiti.pc Conjecture 66 (Written on the Wall II): four readings are false

The conjecture of DeLaVina's Graffiti.pc bounds the forest number $f(G)$ of a connected
graph $G$ below by $2\lceil \mathrm{em}(\overline G)/\deg_{\mathrm{avg}}(G)\rceil$, where
$\mathrm{em}$ is the even mode of the degree sequence and $\deg_{\mathrm{avg}}(G)=2|E|/|V|$.
The definition of the even mode admits two readings, and the ceiling may have been meant as a
floor. Each of the four resulting statements below is shown false. One 37-vertex graph
(twelve triangles and a hub joined by one edge to one vertex of each triangle) refutes all four.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedForestSize G` is the size of a largest induced forest of `G`: the largest
cardinality of a set of vertices whose induced subgraph is acyclic. -/
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

end SimpleGraph

namespace Graffiti66

open SimpleGraph Finset

/-- The number of vertices of `H` of degree `d`. -/
def freq {α : Type*} [Fintype α] (H : SimpleGraph α) [DecidableRel H.Adj] (d : ℕ) : ℕ :=
  #{v | H.degree v = d}

/-- `d` is the even mode of `H` in the first reading: the smallest most frequent
degree among the even degrees that occur. -/
def IsEvenMode {α : Type*} [Fintype α] (H : SimpleGraph α) [DecidableRel H.Adj] (d : ℕ) : Prop :=
  0 < freq H d ∧ Even d ∧
    ∀ k, 0 < freq H k → Even k → freq H k ≤ freq H d ∧ (freq H k = freq H d → d ≤ k)

/-- `d` is the even mode of `H` in the second reading: the smallest even degree among the
degrees of greatest frequency overall. -/
def IsEvenModeGlobal {α : Type*} [Fintype α] (H : SimpleGraph α) [DecidableRel H.Adj]
    (d : ℕ) : Prop :=
  0 < freq H d ∧ Even d ∧
    ∀ k, 0 < freq H k → freq H k ≤ freq H d ∧ (Even k → freq H k = freq H d → d ≤ k)

/-- The conjectured bound at degree `d`, as a real number:
$d / \deg_{\mathrm{avg}}(G)$ with $\deg_{\mathrm{avg}}(G)=2|E|/|V|$. -/
noncomputable def ratio {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (d : ℕ) : ℝ :=
  (d : ℝ) / ((2 * #G.edgeFinset : ℕ) / (Fintype.card α : ℝ))


/-- Graffiti.pc Conjecture 66 as printed (ceiling, first reading of the even mode) is false. -/
theorem conjecture66 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenMode Gᶜ d →
      2 * ⌈ratio G d⌉ ≤ (G.largestInducedForestSize : ℤ) := by
  sorry

/-- The ceiling version with the second reading of the even mode is false. -/
theorem conjecture66_global :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenModeGlobal Gᶜ d →
      2 * ⌈ratio G d⌉ ≤ (G.largestInducedForestSize : ℤ) := by
  sorry

/-- The floor version with the first reading of the even mode is false. -/
theorem conjecture66_floor :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenMode Gᶜ d →
      2 * ⌊ratio G d⌋ ≤ (G.largestInducedForestSize : ℤ) := by
  sorry

/-- The floor version with the second reading of the even mode is false. All four readings
fail simultaneously at the 37-vertex graph above. -/
theorem conjecture66_floor_global :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenModeGlobal Gᶜ d →
      2 * ⌊ratio G d⌋ ≤ (G.largestInducedForestSize : ℤ) := by
  sorry

end Graffiti66
