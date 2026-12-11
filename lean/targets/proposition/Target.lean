import Mathlib

def wishpool_target_prop : Prop :=
  let commonParityCount := fun (a b c : ℕ) =>
    let shortest := min a (min b c)
    Finset.sum (Finset.range (shortest + 1)) (fun j =>
      Nat.choose a ((a - shortest) / 2 + j) *
        Nat.choose b ((b - shortest) / 2 + j) *
        Nat.choose c ((c - shortest) / 2 + j))
  let shortenedLength := fun (parity length : ℕ) =>
    if length % 2 = parity then length - 1 else length
  let zeroEdgeChoices := fun (parity length : ℕ) =>
    if length % 2 = parity then length else 1
  let countWithZeroEdges := fun (parity a b c : ℕ) =>
    zeroEdgeChoices parity a * zeroEdgeChoices parity b * zeroEdgeChoices parity c *
      commonParityCount (shortenedLength parity a) (shortenedLength parity b)
        (shortenedLength parity c)
  let facetCount := fun (a b c : ℕ) =>
    if a % 2 = b % 2 ∧ b % 2 = c % 2 then
      commonParityCount a b c
    else
      countWithZeroEdges 0 a b c + countWithZeroEdges 1 a b c
  ∀ n a b c : ℕ,
    10 ≤ n → 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = n + 1 →
      let k := (n + 1) / 2
      facetCount a b c ≤
        (if n % 2 = 1 then
          if k % 2 = 0 then
            facetCount (k - 1) (k - 1) 2
          else
            facetCount k (k - 2) 2
        else
          if k % 2 = 0 then
            facetCount k k 1
          else
            facetCount (k + 1) (k - 1) 1)
