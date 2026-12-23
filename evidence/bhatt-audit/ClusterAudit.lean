import PrimePrefix
import Target

def clusterRead (primes : Array ℕ) (i : ℕ) : ℕ :=
  (primes[i]?).getD 0

theorem clusterRead_eq (bound i : ℕ) (hi : i < (primesBelow bound).length) :
    clusterRead (primesBelow bound).toArray i = bhattPrime i := by
  simpa [clusterRead, List.getElem?_eq_getElem, hi, bhattPrime] using primesBelow_nth bound i hi

def clusterCheck (primes : Array ℕ) (i n : ℕ) : Bool :=
  decide (0 < n) &&
  decide (i + n < primes.size) &&
  (decide (i = 0) || decide (clusterRead primes (i - 1) + 10 < clusterRead primes i)) &&
  ((List.range (n - 1)).all fun j =>
    decide (clusterRead primes (i + j + 1) ≤ clusterRead primes (i + j) + 10)) &&
  decide (clusterRead primes (i + n - 1) + 10 < clusterRead primes (i + n))

theorem clusterCheck_sound {bound i n : ℕ}
    (h : clusterCheck (primesBelow bound).toArray i n = true) :
    bhattCluster 10 i n := by
  simp only [clusterCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, List.size_toArray] at h
  obtain ⟨⟨⟨⟨hn, hb⟩, hstart⟩, hinside⟩, hlast⟩ := h
  have hprime (j : ℕ) (hj : j < (primesBelow bound).length) :=
    clusterRead_eq bound j hj
  refine ⟨hn, ?_, ?_, ?_⟩
  · exact hstart.imp_right fun hr => by
      rwa [hprime _ (by omega), hprime _ (by omega)] at hr
  · intro j hj
    have hr := hinside j (by omega)
    rwa [hprime _ (by omega), hprime _ (by omega)] at hr
  · rwa [hprime _ (by omega), hprime _ hb] at hlast

theorem bhattStart_succ (k : ℕ) : bhattStart (k + 1) = bhattStart k + bhattLength k := by
  simp [bhattStart, List.range_succ]

def runClusterAudit (primes : Array ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | steps + 1, k, i => clusterCheck primes i (bhattLength k) &&
    runClusterAudit primes steps (k + 1) (i + bhattLength k)

theorem runClusterAudit_sound (bound steps k : ℕ)
    (h : runClusterAudit (primesBelow bound).toArray steps k (bhattStart k) = true) :
    ∀ j < steps, bhattCluster 10 (bhattStart (k + j)) (bhattLength (k + j)) := by
  induction steps generalizing k with
  | zero =>
    intro j hj
    omega
  | succ steps ih =>
    intro j hj
    rw [runClusterAudit, Bool.and_eq_true, ← bhattStart_succ] at h
    cases j with
    | zero => simpa using clusterCheck_sound h.1
    | succ j =>
      simpa [← Nat.add_assoc, Nat.add_right_comm] using ih (k + 1) h.2 j (by omega)
