module

public import E669

public section

/-! # Proved solution

The statements of `Challenge.lean`, proved in `E669/Proof.lean`. -/

open Filter
open scoped Topology EuclideanGeometry

namespace Erdos669

/--
There is a trivial upper bound of $F_k(n) \leq \binom{n}{2}/\binom{k}{2}$.
-/
theorem erdos_669.variants.upper_bound (k n : ℕ) (hk : 2 ≤ k) :
    (maxLinesAtLeast k n : ℝ) ≤ (n.choose 2 : ℝ) / (k.choose 2 : ℝ) :=
  E669Proof.upper_bound k n hk

/--
There is a trivial upper bound of $F_k(n) \leq \binom{n}{2}/\binom{k}{2}$, and hence
$$\lim F_k(n)/n^2 \leq \frac{1}{k(k-1)}.$$
See also [101](https://www.erdosproblems.com/101).

Here the limit is assumed to exist and is called `L`.
-/
theorem erdos_669.variants.limit_le (k : ℕ) (hk : 2 ≤ k) (L : ℝ)
    (hL : Tendsto (fun n : ℕ => (maxLinesAtLeast k n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 L)) :
    L ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) :=
  E669Proof.limit_le k hk L hL

end Erdos669
