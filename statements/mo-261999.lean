import Mathlib

/-!
# Trace class operators convergent series

Source: https://mathoverflow.net/questions/261999
Credit: @isaiahadams7

The post asks:
'On wikipedia it is mentioned that if we are on some (separable) Hilbert space $H$ and there is an ONB $(e_n)$ such that any compact operator $K$ can be written as
$$ K = \sum_{n,m =0}^{\infty} K_{n,m} e_n \otimes e_m.$$
This made me wonder whether the result is still true if $K$ is a trace-class operator and the convergence is assumed to be in trace-norm as well? Does anybody know this?'

`main` states: for a complex Hilbert space `H` with an orthonormal basis `e` indexed by `ℕ` and a
bounded operator `K` of finite trace norm, the square partial sums
`∑_{n,m < N} K_{n,m} e_n ⊗ e_m` converge to `K` in trace norm as `N → ∞`. The whole question is
covered; the Wikipedia statement about compact operators and operator norm is not restated.

Reading choices:
* The double series is read as the limit of square partial sums `lim_N ∑_{m,n=0}^N`. A comment asks
  exactly this and the asker replies 'yes, I mean precisely what you wrote'. The sum over
  `Finset.range N` (indices `< N`) and the sum over indices `≤ N` have the same limit behaviour.
* `H` is a complete complex inner product space with a `HilbertBasis ℕ ℂ H`, that is an orthonormal
  basis `(e_n)_{n ≥ 0}` as in the post; so `H` is separable and infinite dimensional. The basis is
  arbitrary (given first, as the asker insists in a comment).
* `e_n ⊗ e_m` is the rank one operator `x ↦ ⟪e_m, x⟫ e_n` (`InnerProductSpace.rankOne ℂ (e n) (e m)`)
  and `K_{n,m} = ⟪e_n, K e_m⟫` is the matrix coefficient, so that the square partial sum is
  `P_N K P_N` with `P_N` the orthogonal projection onto the span of `e_0, ..., e_{N-1}`. The
  opposite convention for `⊗` (with the matching coefficient) gives the same square partial sums.
* The trace norm of `T` is `tr |T| = ∑ₙ ⟪e_n, |T| e_n⟫` with `|T| = CFC.abs T = sqrt (T* T)`, as a
  value in `ℝ≥0∞`; the terms are nonnegative reals since `|T| ≥ 0`. The trace of a positive operator
  does not depend on the orthonormal basis, so it is computed in the given basis `e`.
  `K` is trace class when its trace norm is finite.
* The answer is read as yes: `main` is the claim that the trace norm of `K` minus the `N`-th square
  partial sum tends to `0`.

Disclosure: there are no answers on the page. A comment by Bill Johnson says 'Yes, of course', since
`e_n ⊗ e_m` in its natural order is a shrinking basis of the compact operators on `ℓ_2`, and
boundedness of the partial sum projections in trace norm follows by duality from the operator norm.
-/

open Filter Topology
open scoped InnerProductSpace ENNReal

namespace OMA.S_mo_261999

/-- The trace norm `tr |T| = ∑ₙ ⟪e_n, |T| e_n⟫` of a bounded operator `T` on a Hilbert space,
computed in the orthonormal basis `e`, as an element of `ℝ≥0∞`. Here `|T| = CFC.abs T`. -/
noncomputable def traceNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (RCLike.re ⟪e n, CFC.abs T (e n)⟫_ℂ)

/-- The `N`-th square partial sum `∑_{n,m < N} K_{n,m} e_n ⊗ e_m` of the matrix expansion of `K` in
the orthonormal basis `e`, where `K_{n,m} = ⟪e_n, K e_m⟫` and `e_n ⊗ e_m` is `x ↦ ⟪e_m, x⟫ e_n`. -/
noncomputable def squarePartialSum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (K : H →L[ℂ] H) (N : ℕ) : H →L[ℂ] H :=
  ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
    ⟪e n, K (e m)⟫_ℂ • InnerProductSpace.rankOne ℂ (e n) (e m)

/-- For every orthonormal basis `(e_n)` of a separable complex Hilbert space and every trace class
operator `K`, the square partial sums of the matrix expansion of `K` converge to `K` in trace
norm. -/
theorem main : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℂ H) (K : H →L[ℂ] H), traceNorm e K < ∞ →
    Tendsto (fun N : ℕ => traceNorm e (K - squarePartialSum e K N)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_261999
