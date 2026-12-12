import Mathlib

/-!
# Lagrange inversion with a skewed parameter

Source: https://mathoverflow.net/questions/115039
Credit: @MMexicann

Gabriel Mitchell's question has two expansion points. At zero a formula
for all real exponents in ordinary formal power series is impossible.
For exponent 1/2 and w(s)=1+s, substitution z=t² would give the first
equation below. For every positive integer exponent the next clause gives
a coefficient formula through finite composition.

The postscript asks about X(t) = exp(t) A(X(qt)) at t=0, with q=-γ.
Write W(s)=A(1+s), Y=X-1. Thus W has constant coefficient 1 and the
equation is Y = raw q W Y. This version makes sense for every real q.
The formula for coefficient n uses n+1 copies of one explicit operator
applied to zero. It does not take earlier coefficients of Y as inputs.
All operations can be truncated at degree n.

At degrees where 1 - W₁ qⁿ vanishes one must test compatibility.
The data b specify tentative values of Y at exactly those degrees.
The last clause specializes to a unique explicit answer in their absence.
The formulas concern formal coefficients and do not assume convergence.
-/

open PowerSeries

namespace OMA.S_mo_115039

abbrev Series := PowerSeries ℝ

noncomputable section

def diagonal (T : Series → Series) : Series :=
  PowerSeries.mk fun n => coeff n (T^[n+1] 0)

def literal (p : ℕ) (hp : p ≠ 0) (w u : Series) : Series :=
  X * w.subst (expand p hp u)

def raw (q : ℝ) (W Y : Series) : Series :=
  PowerSeries.exp ℝ * W.subst (rescale q Y) - 1

def factor (q : ℝ) (W : Series) (n : ℕ) := coeff 1 W * q^n

def remainder (q : ℝ) (W Y : Series) (n : ℕ) :=
  coeff n (raw q W Y) - factor q W n * coeff n Y

def shift (q : ℝ) (W : Series) (b : ℕ → ℝ) (Y : Series) : Series :=
  PowerSeries.mk fun n => if n = 0 then 0 else
    if factor q W n = 1 then b n else remainder q W Y n / (1 - factor q W n)

def answer (q : ℝ) (W : Series) (b : ℕ → ℝ) := diagonal (shift q W b)

def Compatible (q : ℝ) (W : Series) (b : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → factor q W n = 1 → remainder q W (answer q W b) n = 0

theorem main :
    (¬ ∃ u : Series, expand 2 (by decide) u = X^2 * (1+u)) ∧
    (∀ (p : ℕ) (hp : p ≠ 0) (w u : Series),
      u = literal p hp w u ↔ u = diagonal (literal p hp w)) ∧
    ∀ (q : ℝ) (W : Series), constantCoeff W = 1 →
      (∀ Y : Series, constantCoeff Y = 0 ∧ Y = raw q W Y ↔
        ∃ b, Compatible q W b ∧ Y = answer q W b) ∧
      (∀ (b : ℕ → ℝ) (n : ℕ), 0 < n → factor q W n = 1 →
        coeff n (answer q W b) = b n) ∧
      ((∀ n : ℕ, 0 < n → factor q W n ≠ 1) →
        ∀ Y : Series, constantCoeff Y = 0 ∧ Y = raw q W Y ↔ Y = answer q W 0) := by
  sorry

end

end OMA.S_mo_115039
