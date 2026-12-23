import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Nth
import Mathlib.Data.List.Sort

def fastPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (n.minFac == n)

@[simp] theorem fastPrime_iff (n : ℕ) : fastPrime n = true ↔ Nat.Prime n := by
  simp [fastPrime, Nat.prime_def_minFac]

def primesBelow (bound : ℕ) : List ℕ :=
  (List.range bound).filter fastPrime

theorem primesBelow_sorted (bound : ℕ) : (primesBelow bound).SortedLT :=
  List.pairwise_lt_range.filter _ |>.sortedLT

theorem primesBelow_length (bound : ℕ) :
    (primesBelow bound).length = Nat.count Nat.Prime bound := by
  have heq : fastPrime = fun p => decide (Nat.Prime p) := by
    funext p
    by_cases hp : Nat.Prime p
    · exact ((fastPrime_iff p).mpr hp).trans (decide_eq_true hp).symm
    · have hf : fastPrime p = false := Bool.eq_false_iff.mpr fun ht => hp ((fastPrime_iff p).mp ht)
      exact hf.trans (decide_eq_false hp).symm
  simp [primesBelow, heq, Nat.count, List.countP_eq_length_filter]

theorem primesBelow_nth (bound i : ℕ) (hi : i < (primesBelow bound).length) :
    (primesBelow bound)[i] = Nat.nth Nat.Prime i := by
  let l := primesBelow bound
  let compared := List.ofFn (fun j : Fin l.length => Nat.nth Nat.Prime j.val)
  have hinf := Nat.infinite_setOfPred_prime
  have hsorted : compared.SortedLT :=
    List.sortedLT_ofFn_iff.mpr (fun _ _ h => Nat.nth_lt_nth hinf |>.mpr h)
  have hmem (p : ℕ) : p ∈ l ↔ p ∈ compared := by
    change p ∈ primesBelow bound ↔ p ∈ List.ofFn _
    simp only [primesBelow, List.mem_filter, List.mem_range, fastPrime_iff, List.mem_ofFn]
    constructor
    · rintro ⟨hlt, hp⟩
      refine ⟨⟨Nat.count Nat.Prime p, ?_⟩, Nat.nth_count hp⟩
      rw [show l.length = Nat.count Nat.Prime bound from primesBelow_length bound]
      exact Nat.count_strict_mono hp hlt
    · rintro ⟨j, rfl⟩
      have hj : j.val < Nat.count Nat.Prime bound := by
        rw [← primesBelow_length bound]
        exact j.isLt
      exact ⟨Nat.nth_lt_of_lt_count hj, Nat.nth_mem_of_infinite hinf j⟩
  have hlist : l = compared :=
    List.SortedLT.eq_of_mem_iff (primesBelow_sorted bound) hsorted hmem
  have hget := congrArg (fun l : List ℕ => l[i]?) hlist
  simpa [l, compared, List.getElem?_eq_getElem, hi] using hget
