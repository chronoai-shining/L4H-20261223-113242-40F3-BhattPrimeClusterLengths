import ClusterAudit

def endGapCheck : ℕ → ℕ → List ℕ → Bool
  | 0, previous, next :: _ => decide (previous + 10 < next)
  | len + 1, previous, next :: rest => decide (next ≤ previous + 10) &&
      endGapCheck len next rest
  | _, _, [] => false

def startGapCheck (previous : Option ℕ) (next : ℕ) : Bool :=
  match previous with
  | none => true
  | some p => decide (p + 10 < next)

def streamClusterCheck (previous : Option ℕ) (xs : List ℕ) (len : ℕ) : Bool :=
  match xs with
  | [] => false
  | x :: rest => decide (0 < len) && startGapCheck previous x && endGapCheck (len - 1) x rest

def streamAudit : ℕ → ℕ → Option ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | steps + 1, k, previous, xs =>
      let len := bhattLength k
      streamClusterCheck previous xs len &&
        streamAudit steps (k + 1) xs[len - 1]? (xs.drop len)

theorem endGapCheck_spec (len previous : ℕ) (xs : List ℕ)
    (h : endGapCheck len previous xs = true) :
    ∃ hlen : len < xs.length,
      (∀ j (hj : j < len), xs[j]'(by omega) ≤
        (if j = 0 then previous else (xs[j - 1]?).getD 0) + 10) ∧
      (if len = 0 then previous else (xs[len - 1]?).getD 0) + 10 < xs[len] := by
  induction len generalizing previous xs with
  | zero =>
    cases xs with
    | nil => simp [endGapCheck] at h
    | cons x xs => simpa [endGapCheck] using h
  | succ len ih =>
    cases xs with
    | nil => simp [endGapCheck] at h
    | cons x xs =>
      simp only [endGapCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hlen, hinside, hlast⟩ := ih x xs h.2
      refine ⟨by simpa, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => simpa using h.1
        | succ j =>
          have hj' : j < len := by omega
          cases j with
          | zero => simpa using hinside 0 hj'
          | succ j => simpa using hinside (j + 1) hj'
      · cases len with
        | zero => simpa using hlast
        | succ len => simpa using hlast

def previousPrime (l : List ℕ) (i : ℕ) : Option ℕ :=
  if i = 0 then none else l[i - 1]?

theorem streamClusterCheck_sound {bound i n : ℕ}
    (h : streamClusterCheck (previousPrime (primesBelow bound) i)
      ((primesBelow bound).drop i) n = true) :
    bhattCluster 10 i n := by
  let l := primesBelow bound
  change streamClusterCheck (previousPrime l i) (l.drop i) n = true at h
  cases hs : l.drop i with
  | nil => simp [hs, streamClusterCheck] at h
  | cons x xs =>
    simp only [hs, streamClusterCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, hfront⟩, htail⟩ := h
    obtain ⟨hlen, hint, hlast⟩ := endGapCheck_spec (n - 1) x xs htail
    have hdrop := congrArg List.length hs
    rw [List.length_drop, List.length_cons] at hdrop
    have hbound : i + n < l.length := by omega
    have hget (j : ℕ) : (x :: xs)[j]? = l[i + j]? := by
      rw [← hs, List.getElem?_drop]
    have read (j : ℕ) (hj : j < l.length) : l[j]?.getD 0 = bhattPrime j := by
      simpa [l, List.getElem?_eq_getElem, hj, bhattPrime] using primesBelow_nth bound j hj
    have readDrop (j : ℕ) (hj : j ≤ n) : (x :: xs)[j]?.getD 0 = bhattPrime (i + j) := by
      rw [hget, read _ (by omega)]
    have first : x = bhattPrime i := by simpa using readDrop 0 (by omega)
    refine ⟨hn, ?_, ?_, ?_⟩
    · by_cases hi : i = 0
      · exact Or.inl hi
      · right
        have hb : i - 1 < l.length := by omega
        have hp := read (i - 1) hb
        simp only [List.getElem?_eq_getElem hb, Option.getD_some] at hp
        simp only [previousPrime, hi, ite_false, List.getElem?_eq_getElem hb, startGapCheck,
          decide_eq_true_eq] at hfront
        rw [hp, first] at hfront
        exact hfront
    · intro j hj
      have hleft := readDrop j (by omega)
      have hright := readDrop (j + 1) hj.le
      rw [← Nat.add_assoc] at hright
      have hk : j < n - 1 := by omega
      have hx := hint j hk
      rw [← hleft, ← hright, List.getElem?_eq_getElem (by simp; omega)]
      cases j with
      | zero => simpa using hx
      | succ j => simpa using hx
    · have hright := readDrop n le_rfl
      have hleft := readDrop (n - 1) (by omega)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp only [Nat.succ_sub_one] at hlast hleft
      rw [show i + (m + 1) - 1 = i + m by omega]
      rw [← hleft, ← hright, List.getElem?_eq_getElem (by simp; omega)]
      cases m with
      | zero => simpa [List.getElem?_eq_getElem hlen] using hlast
      | succ m =>
        simpa [List.getElem?_eq_getElem (by omega : m < xs.length),
          List.getElem?_eq_getElem (by omega : m + 1 < xs.length)] using hlast

theorem streamAudit_sound (bound steps k : ℕ)
    (h : streamAudit steps k (previousPrime (primesBelow bound) (bhattStart k))
      ((primesBelow bound).drop (bhattStart k)) = true) :
    ∀ j < steps, bhattCluster 10 (bhattStart (k + j)) (bhattLength (k + j)) := by
  induction steps generalizing k with
  | zero =>
    intro j hj
    omega
  | succ steps ih =>
    intro j hj
    rw [streamAudit, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using streamClusterCheck_sound h.1
    | succ j =>
      have hc := streamClusterCheck_sound h.1
      have hpos := hc.1
      have hnext := h.2
      rw [List.drop_drop, List.getElem?_drop] at hnext
      rw [show bhattStart k + (bhattLength k - 1) = bhattStart (k + 1) - 1 by
        rw [bhattStart_succ]
        omega] at hnext
      rw [← bhattStart_succ] at hnext
      have hnextpos : bhattStart (k + 1) ≠ 0 := by rw [bhattStart_succ]; omega
      simpa [← Nat.add_assoc, Nat.add_right_comm] using
        ih (k + 1) (by simpa [previousPrime, hnextpos] using hnext) j (by omega)
