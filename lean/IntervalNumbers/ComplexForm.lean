module

public import IntervalNumbers.ClassicalLimits

@[expose] public section

/-!
# The complex form `0 · ∞` (paper §7.3)

The framework of this library is real: its values are intervals of `[-∞, ∞]`, and Rule I selects
`Ω = [0, ∞]` as the value of `0 · ∞` by restricting the vanishing factor to nonnegative reals,
for which the limits of the products fill exactly `Ω` (paper Proposition 3.5).

In the complex plane no such selection is available. For every complex number `c`, the real
sequence `w n = n + 1` tends to `+∞`, the complex sequence `z n = c / (n + 1)` tends to `0`, and
the products `z n * w n` equal `c` for every `n`. So every complex number is a limit of products
`z n * w n` with `z n → 0` in `ℂ` and `w n → +∞` along the nonnegative reals: the set of limits
of the form `0 · ∞` is the whole plane, and no proper subset of `ℂ` can be its value. For this
reason the framework is not extended to the complex numbers.

## Main declaration

* `IntervalNumber.tendsto_zero_mul_infty`
-/

open scoped IntervalNumber

open Filter Topology

noncomputable section

namespace IntervalNumber

/-- **Every complex number is a limit of the complex form `0 · ∞`**: with the real sequence
`w n = n + 1`, which tends to `+∞`, and `z n = c / (n + 1)`, which tends to `0`, the products
`z n * w n` equal `c`, for every complex number `c`. -/
theorem tendsto_zero_mul_infty (c : ℂ) :
    Tendsto (fun n : ℕ => c / ((n : ℂ) + 1)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop ∧
      Tendsto (fun n : ℕ => (c / ((n : ℂ) + 1)) * ((n : ℂ) + 1)) atTop (𝓝 c) := by
  refine ⟨?_, tendsto_add_one_atTop, ?_⟩
  · have h0 := (Continuous.tendsto (f := Complex.ofReal) Complex.continuous_ofReal 0).comp
      tendsto_inv_add_one
    have h : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using h0
    have h2 : Tendsto (fun n : ℕ => c * (((n : ℝ) + 1)⁻¹ : ℂ)) atTop (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul h
    simpa [div_eq_mul_inv] using h2
  · have h : ∀ n : ℕ, (c / ((n : ℂ) + 1)) * ((n : ℂ) + 1) = c := by
      intro n
      refine div_mul_cancel₀ c ?_
      have hn : ((n : ℝ) + 1 : ℝ) ≠ 0 := by positivity
      exact_mod_cast hn
    simp only [h]
    exact tendsto_const_nhds

end IntervalNumber

end
