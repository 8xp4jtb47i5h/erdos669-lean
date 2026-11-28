module

public import E669.Defs

@[expose] public section

/-!
# The trivial bounds for Erdős Problem 669

Two distinct points determine one line, so the lines through at least `k` points of an
`n`-point set carry pairwise disjoint sets of ordered pairs of points, each of size at least
`k (k - 1)`. Hence there are at most `n (n - 1) / (k (k - 1))` such lines.
-/

open scoped EuclideanGeometry
open Erdos669

namespace E669Proof


/-- Two distinct points of the line spanned by `p₀ ≠ q₀` span the same line. -/
lemma affineSpan_pair_eq {p₀ q₀ p q : ℝ²} (h₀ : p₀ ≠ q₀) (hp : p ∈ affineSpan ℝ {p₀, q₀})
    (hq : q ∈ affineSpan ℝ {p₀, q₀}) (hpq : p ≠ q) :
    affineSpan ℝ {p, q} = affineSpan ℝ {p₀, q₀} := by
  have hle : affineSpan ℝ {p, q} ≤ affineSpan ℝ {p₀, q₀} := by
    apply affineSpan_le.2
    intro x hx
    rcases hx with rfl | rfl
    · exact hp
    · simpa using hq
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ ⟨p, left_mem_affineSpan_pair ℝ p q⟩ hle
  have hd := AffineSubspace.direction_le hle
  rw [direction_affineSpan, direction_affineSpan] at hd ⊢
  apply Submodule.eq_of_le_of_finrank_eq hd
  rw [vectorSpan_pair, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.2 hpq),
    finrank_span_singleton (vsub_ne_zero.2 h₀)]

lemma ncard_inter_eq (L : AffineSubspace ℝ ℝ²) (S : Finset ℝ²) [DecidablePred (· ∈ L)] :
    ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = (S.filter (· ∈ L)).card := by
  have : (L : Set ℝ²) ∩ (S : Set ℝ²) = ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [this, Set.ncard_coe_finset]

/-- Double counting: lines through at least `k` points of `S` carry disjoint sets of ordered pairs. -/
lemma card_mul_le (k : ℕ) (S : Finset ℝ²) (T : Finset (AffineSubspace ℝ ℝ²))
    (hT : ∀ L ∈ T, L ∈ linesWithAtLeastPointsFor k (S : Set ℝ²)) :
    T.card * (k * k - k) ≤ S.card * S.card - S.card := by
  classical
  have hdisj : (T : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (S.filter (· ∈ L)).offDiag) := by
    intro L hL L' hL' hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    simp only [Finset.mem_offDiag, Finset.mem_filter] at h1 h2
    obtain ⟨⟨p₀, -, q₀, -, h₀, rfl⟩, -⟩ := hT L hL
    obtain ⟨⟨p₁, -, q₁, -, h₁, rfl⟩, -⟩ := hT L' hL'
    apply hne
    rw [← affineSpan_pair_eq h₀ h1.1.2 h1.2.1.2 h1.2.2, affineSpan_pair_eq h₁ h2.1.2 h2.2.1.2 h2.2.2]
  have hsub : T.biUnion (fun L => (S.filter (· ∈ L)).offDiag) ⊆ S.offDiag := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    obtain ⟨_, _, h⟩ := hx
    exact ⟨h.1.1, h.2.1.1, h.2.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.offDiag_card] at hcard
  have hterm : ∀ L ∈ T, k * k - k ≤ ((S.filter (· ∈ L)).offDiag).card := by
    intro L hL
    have hk : k ≤ (S.filter (· ∈ L)).card := by
      have := (hT L hL).2
      rwa [ncard_inter_eq] at this
    rw [Finset.offDiag_card]
    set m := (S.filter (· ∈ L)).card
    have e1 : k * k - k = k * (k - 1) := by rw [Nat.mul_sub, mul_one]
    have e2 : m * m - m = m * (m - 1) := by rw [Nat.mul_sub, mul_one]
    rw [e1, e2]
    exact Nat.mul_le_mul hk (by omega)
  calc T.card * (k * k - k) = T.card • (k * k - k) := (smul_eq_mul _ _).symm
    _ ≤ ∑ L ∈ T, ((S.filter (· ∈ L)).offDiag).card := Finset.card_nsmul_le_sum _ _ _ hterm
    _ ≤ S.card * S.card - S.card := hcard

lemma lines_finite (k : ℕ) (S : Finset ℝ²) :
    (linesWithAtLeastPointsFor k (S : Set ℝ²)).Finite := by
  refine ((S.finite_toSet.prod S.finite_toSet).image
    (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2})).subset ?_
  rintro L ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩
  exact ⟨(p, q), Set.mk_mem_prod hp hq, rfl⟩

/-- Every count in `lineCountsAtLeast k n` is at most `C(n,2)/C(k,2)`. -/
lemma count_le (k n m : ℕ) (hk : 2 ≤ k) (hm : m ∈ lineCountsAtLeast k n) :
    (m : ℝ) ≤ (n.choose 2 : ℝ) / (k.choose 2 : ℝ) := by
  obtain ⟨S, hS, rfl⟩ := hm
  have hfin := lines_finite k S
  have h := card_mul_le k S hfin.toFinset (fun L hL => hfin.mem_toFinset.1 hL)
  rw [← Set.ncard_eq_toFinset_card _ hfin, hS] at h
  set m := (linesWithAtLeastPointsFor k (S : Set ℝ²)).ncard
  have hk2 : (0 : ℝ) < (k.choose 2 : ℝ) := by
    have : 0 < k.choose 2 := Nat.choose_pos hk
    exact_mod_cast this
  rw [le_div_iff₀ hk2, Nat.cast_choose_two, Nat.cast_choose_two]
  have e1 : k * k - k = k * (k - 1) := by rw [Nat.mul_sub, mul_one]
  have e2 : n * n - n = n * (n - 1) := by rw [Nat.mul_sub, mul_one]
  rw [e1, e2] at h
  have h' : (m : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    have hk1 : 1 ≤ k := by omega
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : m * (k * (k - 1)) ≤ 0 := by simpa using h
      have hkk : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
      have : m = 0 := by nlinarith
      simp [this]
    · have := h
      have hcast : ((m * (k * (k - 1)) : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast [Nat.cast_sub hk1, Nat.cast_sub (show 1 ≤ n by omega)] at hcast
      linarith
  nlinarith

theorem upper_bound (k n : ℕ) (hk : 2 ≤ k) :
    (maxLinesAtLeast k n : ℝ) ≤ (n.choose 2 : ℝ) / (k.choose 2 : ℝ) := by
  set B := (n.choose 2 : ℝ) / (k.choose 2 : ℝ)
  have hB : 0 ≤ B := by positivity
  have hle : maxLinesAtLeast k n ≤ ⌊B⌋₊ := by
    unfold maxLinesAtLeast
    exact csSup_le' fun m hm => Nat.le_floor (count_le k n m hk hm)
  calc (maxLinesAtLeast k n : ℝ) ≤ (⌊B⌋₊ : ℝ) := by exact_mod_cast hle
    _ ≤ B := Nat.floor_le hB

open Filter Topology in
theorem limit_le (k : ℕ) (hk : 2 ≤ k) (L : ℝ)
    (hL : Tendsto (fun n : ℕ => (maxLinesAtLeast k n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 L)) :
    L ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
  have hkk : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  apply le_of_tendsto hL
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hub := upper_bound k n hk
  rw [Nat.cast_choose_two, Nat.cast_choose_two] at hub
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hn2]
  calc (maxLinesAtLeast k n : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 / ((k : ℝ) * ((k : ℝ) - 1) / 2) := hub
    _ = (n : ℝ) * ((n : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)) := by field_simp
    _ ≤ (n : ℝ) ^ 2 / ((k : ℝ) * ((k : ℝ) - 1)) := by
        apply div_le_div_of_nonneg_right _ hkk.le; nlinarith
    _ = 1 / ((k : ℝ) * ((k : ℝ) - 1)) * (n : ℝ) ^ 2 := by ring

end E669Proof
