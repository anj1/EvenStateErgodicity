import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Group.Nat.Even

/-!
# Complete ergodicity for even-state semi-infinite cellular automata

Shiraishi and Takesue, *Complete ergodicity in one-dimensional reversible
cellular automata*, [§§2.2 and 8](https://arxiv.org/pdf/2408.06691).
Since a site reads only itself and its left neighbour, each finite prefix
evolves autonomously under equations (8) and (9).
-/

namespace EvenStateCA

/-- On a finite nonempty type, this says that all states form one cycle. -/
def FullCycle {α : Type*} (f : α → α) : Prop :=
  ∀ x y : α, ∃ t : ℕ, f^[t] x = y

/-- The boundary drive is a full cycle. Every interior site uses the same
family of permutations indexed by the state of its left neighbour. -/
structure Rule (k : ℕ) where
  boundary : Equiv.Perm (Fin k)
  boundary_cycle : FullCycle boundary
  transition : Fin k → Equiv.Perm (Fin k)

/-- The first `n` sites, with site zero at the driven boundary. -/
abbrev Prefix (k n : ℕ) := Fin n → Fin k

/-- One simultaneous update on a prefix of length `n + 1`.
Both arguments of the interior update are read from the old configuration `x`. -/
def step {k n : ℕ} (r : Rule k) (x : Prefix k (n + 1)) : Prefix k (n + 1) :=
  Fin.cases (r.boundary (x 0)) fun i => r.transition (x i.castSucc) (x i.succ)

/-- At each positive length, all prefix configurations lie on one orbit. -/
def CompletelyErgodic {k : ℕ} (r : Rule k) : Prop :=
  ∀ n : ℕ, FullCycle (step (n := n) r)

/-- Does some even alphabet size at least six admit a completely ergodic rule? -/
def EvenStateErgodicityProblem : Prop :=
  ∃ k : ℕ, 6 ≤ k ∧ Even k ∧ ∃ r : Rule k, CompletelyErgodic r

end EvenStateCA
