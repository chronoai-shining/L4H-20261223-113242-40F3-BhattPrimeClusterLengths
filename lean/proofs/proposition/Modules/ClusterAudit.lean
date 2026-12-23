import PrimePrefix
import Target

def clusterRead (primes : Array ℕ) (i : ℕ) : ℕ :=
  (primes[i]?).getD 0

theorem clusterRead_eq (bound i : ℕ) (hi : i < (primesBelow bound).length) :
    clusterRead (primesBelow bound).toArray i = bhattPrime i := by
  simpa [clusterRead, List.getElem?_eq_getElem, hi, bhattPrime] using primesBelow_nth bound i hi

theorem bhattStart_succ (k : ℕ) : bhattStart (k + 1) = bhattStart k + bhattLength k := by
  simp [bhattStart, List.range_succ]
