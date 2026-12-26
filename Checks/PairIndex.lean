import JabinWang.PairSupport

/-!
# Small cases of the cancellation test for Theorem 4

Interpret each position as a directed edge from its first label to its second.
In each of the first two examples, particle 1 occurs once and particle 0 occurs
three times. The first example needs centering in the first argument, and the
second needs centering in the second argument. A zero joint mean alone gives
no guarantee that the integral vanishes when one coordinate is held fixed.
-/

namespace JabinWang.Checks

-- Edges (0, 0) and (1, 0). Only the first word contains label 1.
example : ¬ Compatible (id : MultiIndex 2 2) (fun _ => 0) := by decide

-- Edges (0, 0) and (0, 1). Only the second word contains label 1.
example : ¬ Compatible (fun _ => 0) (id : MultiIndex 2 2) := by decide

-- A loop uses its label twice, even for a single edge.
example : Compatible (fun _ : Fin 1 => (1 : Fin 2)) (fun _ => 1) := by decide

-- All diagonal pairs are allowed, even if each word has singletons.
example {N p : ℕ} (I : MultiIndex N p) : Compatible I I := by
  intro b
  omega

-- Edges (0, 1) and (1, 0). Both vertices occur once in each word.
example : Compatible (id : MultiIndex 2 2) Fin.rev := by decide

-- A new label in the second word is permitted when it occurs twice.
example : Compatible (fun _ : Fin 2 => (0 : Fin 2)) (fun _ => 1) := by decide

-- The empty pair is the unique term in the zeroth moment.
example : (compatiblePairs 0 0).card = 1 := by decide

-- Only loops remain at first order.
example : (compatiblePairs 2 1).card = 2 := by decide

-- For four endpoints there are two constant assignments and six balanced ones.
example : (compatiblePairs 2 2).card = 8 := by decide

-- With three labels, choose one constant label or one of three unordered pairs.
example : (compatiblePairs 3 2).card = 21 := by decide

end JabinWang.Checks
