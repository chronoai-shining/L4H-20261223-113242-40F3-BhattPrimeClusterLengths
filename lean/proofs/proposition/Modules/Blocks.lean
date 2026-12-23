import StreamAudit

def primesIn (lo hi : ℕ) : List ℕ :=
  (List.range' lo (hi - lo)).filter fastPrime

theorem primesIn_join {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    primesIn a c = primesIn a b ++ primesIn b c := by
  have h₁ : a + (b - a) = b := by omega
  have h₂ : b - a + (c - b) = c - a := by omega
  unfold primesIn
  rw [← List.filter_append]
  congr 1
  simpa only [h₁, h₂] using (@List.range'_append_1 a (b - a) (c - b)).symm

theorem primesIn_join_checked {a b c : ℕ} {xs ys : List ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hx : primesIn a b = xs) (hy : primesIn b c = ys) :
    primesIn a c = xs ++ ys :=
  (primesIn_join hab hbc).trans (congrArg₂ List.append hx hy)

private theorem range_split {lo hi : ℕ} (h : lo ≤ hi) :
    List.range hi = List.range lo ++ List.range' lo (hi - lo) := by
  simpa only [zero_add, Nat.add_sub_of_le h, ← List.range_eq_range'] using
    (@List.range'_append_1 0 lo (hi - lo)).symm

private theorem primes_split {lo hi : ℕ} (h : lo ≤ hi) :
    primesBelow hi = primesBelow lo ++ primesIn lo hi := by
  simp only [primesBelow, primesIn, range_split h, List.filter_append]

private theorem primes_succ (hi : ℕ) (hp : fastPrime hi = true) :
    primesBelow (hi + 1) = primesBelow hi ++ [hi] := by
  simp [primesBelow, List.range_succ, hp]

private theorem start_add (k steps : ℕ) :
    bhattStart (k + steps) = bhattStart k + ((List.range' k steps).map bhattLength).sum := by
  simp only [bhattStart, range_split (show k ≤ k + steps by omega),
    List.map_append, List.sum_append, Nat.add_sub_cancel_left]

private theorem previous_append (l r : List ℕ) :
    previousPrime (l ++ r) l.length = l.getLast? := by
  cases l with
  | nil => simp [previousPrime]
  | cons a l =>
    have h : (a :: l).length - 1 < (a :: l).length := by simp
    have hne : (a :: l).length ≠ 0 := by simp
    simp only [previousPrime, hne, ↓reduceIte]
    rw [List.getElem?_append_left h, List.getLast?_eq_getElem?]

structure ClusterState where
  index : ℕ
  lower : ℕ
  previous : Option ℕ

def ClusterState.valid (s : ClusterState) : Prop :=
  (primesBelow s.lower).length = bhattStart s.index ∧
  (primesBelow s.lower).getLast? = s.previous

def encodedLengths (k steps : ℕ) : List ℕ :=
  let row := (bhattCounts[k / 200]?).getD ""
  ((row.toList.drop (k % 200)).take steps).map fun c => c.toNat - 64

theorem encodedLengths_eq (k steps : ℕ) (hfit : k % 200 + steps ≤ 200)
    (hlen : ((bhattCounts[k / 200]?).getD "").toList.length = 200) :
    (List.range' k steps).map bhattLength = encodedLengths k steps := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range', encodedLengths, List.length_take,
      List.length_drop, hlen]
    omega
  · intro i h₁ h₂
    have hi : i < steps := by simpa only [List.length_map, List.length_range'] using h₁
    have hdiv : (k + i) / 200 = k / 200 := by omega
    have hmod : (k + i) % 200 = k % 200 + i := by omega
    have hchar : k % 200 + i < ((bhattCounts[k / 200]?).getD "").toList.length := by
      rw [hlen]
      omega
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul, encodedLengths,
      List.getElem_take, List.getElem_drop, bhattLength, hdiv, hmod]
    rw [List.getElem?_eq_getElem hchar]
    rfl

def auditLengths : List ℕ → Option ℕ → List ℕ → Bool
  | [], _, _ => true
  | len :: rest, previous, xs =>
    streamClusterCheck previous xs len &&
      auditLengths rest xs[len - 1]? (xs.drop len)

private theorem auditLengths_eq (steps k : ℕ) (prev : Option ℕ) (xs : List ℕ) :
    auditLengths ((List.range' k steps).map bhattLength) prev xs =
      streamAudit steps k prev xs := by
  induction steps generalizing k prev xs with
  | zero => rfl
  | succ steps ih =>
    simp only [List.range'_succ, List.map_cons, auditLengths, streamAudit]
    rw [ih]

def checkClusterBlock (s t : ClusterState) (ps lengths : List ℕ) : Bool :=
  decide (s.lower ≤ t.lower ∧ s.index ≤ t.index) && fastPrime t.lower &&
    decide (ps.length = lengths.sum) &&
    decide (ps.getLast?.or s.previous = t.previous) &&
    auditLengths lengths s.previous (ps ++ [t.lower])

def VerifiedClusterBlock (s t : ClusterState) : Prop :=
  ∃ ps lengths : List ℕ, primesIn s.lower t.lower = ps ∧
    (List.range' s.index (t.index - s.index)).map bhattLength = lengths ∧
    checkClusterBlock s t ps lengths = true

theorem ClusterState.validStart : (ClusterState.mk 0 0 none).valid := by
  simp [ClusterState.valid, primesBelow, bhattStart]

theorem checkClusterBlock_sound {s t : ClusterState} (hs : s.valid)
    (h : VerifiedClusterBlock s t) :
    t.valid ∧ ∀ k, s.index ≤ k → k < t.index → bhattCluster 10 (bhattStart k) (bhattLength k) := by
  obtain ⟨hsLen, hsPrev⟩ := hs
  obtain ⟨ps, lengths, rfl, rfl, h⟩ := h
  simp only [checkClusterBlock, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hlo, hIndex⟩, hPrime⟩, hLen⟩, hPrev⟩, hAudit⟩ := h
  rw [auditLengths_eq] at hAudit
  have hSplit := primes_split hlo
  have hNext : primesBelow (t.lower + 1) =
      primesBelow s.lower ++ (primesIn s.lower t.lower ++ [t.lower]) := by
    rw [primes_succ _ hPrime, hSplit, List.append_assoc]
  have hvalid : t.valid := by
    constructor
    · rw [hSplit, List.length_append, hsLen, hLen, ← start_add, Nat.add_sub_of_le hIndex]
    · simpa only [hSplit, List.getLast?_append, hsPrev] using hPrev
  have hChecks : ∀ j < t.index - s.index,
      bhattCluster 10 (bhattStart (s.index + j)) (bhattLength (s.index + j)) := by
    apply streamAudit_sound (t.lower + 1)
    rw [← hsLen, hNext, previous_append, List.drop_left, hsPrev]
    exact hAudit
  refine ⟨hvalid, fun k hk₀ hk₁ => ?_⟩
  simpa only [Nat.add_sub_of_le hk₀] using hChecks (k - s.index) (by omega)

inductive ClusterAuditPath : ClusterState → ClusterState → Prop
  | nil {s} : ClusterAuditPath s s
  | cons {s t u} : VerifiedClusterBlock s t →
      ClusterAuditPath t u → ClusterAuditPath s u

theorem ClusterAuditPath.sound {s t : ClusterState} (hc : ClusterAuditPath s t) (hs : s.valid) :
    ∀ k, s.index ≤ k → k < t.index → bhattCluster 10 (bhattStart k) (bhattLength k) := by
  induction hc with
  | nil => intro k h₁ h₂; omega
  | @cons s t u h path ih =>
    obtain ⟨ht, hmid⟩ := checkClusterBlock_sound hs h
    intro k h₁ h₂
    by_cases hm : k < t.index
    · exact hmid k h₁ hm
    · exact ih ht k (le_of_not_gt hm) h₂
