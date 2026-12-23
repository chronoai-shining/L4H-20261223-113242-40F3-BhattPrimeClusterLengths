import StreamAudit

private def smallPrimes : Array ℕ := (primesBelow 480).toArray

theorem six_clusters_checked : streamAudit 6 0 none (primesBelow 480) = true := by
  decide +kernel

theorem first_six_bhatt_clusters :
    ∀ k < 6, bhattCluster 10 (bhattStart k) (bhattLength k) := by
  simpa [bhattStart, previousPrime] using streamAudit_sound 480 6 0 six_clusters_checked

theorem bhatt_four_examples :
    bhattExample 0 2 113 30 ∧ bhattExample 1 127 199 16 ∧
    bhattExample 2 211 211 1 ∧ bhattExample 5 331 467 25 := by
  have reads :
      clusterRead smallPrimes 0 = 2 ∧ clusterRead smallPrimes 29 = 113 ∧
      clusterRead smallPrimes 30 = 127 ∧ clusterRead smallPrimes 45 = 199 ∧
      clusterRead smallPrimes 46 = 211 ∧ clusterRead smallPrimes 66 = 331 ∧
      clusterRead smallPrimes 90 = 467 := by
    decide +kernel
  have hb : 90 < (primesBelow 480).length := by decide +kernel
  have eq (i : ℕ) (hi : i ≤ 90) :=
    clusterRead_eq 480 i (hi.trans_lt hb)
  unfold smallPrimes at reads
  rw [eq 0 (by decide), eq 29 (by decide), eq 30 (by decide), eq 45 (by decide),
    eq 46 (by decide), eq 66 (by decide), eq 90 le_rfl] at reads
  obtain ⟨h0, h29, h30, h45, h46, h66, h90⟩ := reads
  have data :
      bhattLength 0 = 30 ∧ bhattStart 0 = 0 ∧
      bhattLength 1 = 16 ∧ bhattStart 1 = 30 ∧
      bhattLength 2 = 1 ∧ bhattStart 2 = 46 ∧
      bhattLength 5 = 25 ∧ bhattStart 5 = 66 := by
    decide +kernel
  obtain ⟨hn0, hs0, hn1, hs1, hn2, hs2, hn5, hs5⟩ := data
  simp only [bhattExample, hn0, hs0, hn1, hs1, hn2, hs2, hn5, hs5]
  exact ⟨⟨True.intro, h0, h29⟩, ⟨True.intro, h30, h45⟩, ⟨True.intro, h46, h46⟩, ⟨True.intro, h66, h90⟩⟩

theorem bhatt_target_of_full_audit
    (h : streamAudit 10000 0 none (primesBelow 279480) = true) : wishpool_target_prop := by
  refine ⟨?_, bhatt_four_examples⟩
  have casesChecked : ∀ j < 10000, bhattCluster 10 (bhattStart j) (bhattLength j) := by
    simpa [bhattStart, previousPrime] using streamAudit_sound 279480 10000 0 h
  exact fun k => casesChecked k.val k.isLt
