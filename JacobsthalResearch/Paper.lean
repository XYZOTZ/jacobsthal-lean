import Mathlib

open Real Filter
open scoped Topology

namespace JacobsthalResearch.Paper
noncomputable section
attribute [local instance] Classical.propDecidable

/-!
这份文件只导入 Mathlib。所有筛法符号在此给出，余数是任意整数。
只需检查比例 s 接近 2 的范围，因此 f₀、F 都可使用该邻域的初等表达式。
-/

def N (Y : ℕ) (z : ℝ) (A : ℕ → ℤ) : ℕ :=
  ((Finset.Icc 1 Y).filter (fun n : ℕ =>
    ∀ p : ℕ, p.Prime → (p:ℝ) ≤ z → ¬ Int.ModEq (p:ℤ) n (A p))).card

def V (z : ℝ) := ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1-(p:ℝ)⁻¹)

def E := exp eulerMascheroniConstant

def M := 4*E*(E-1)-1

def I (u : ℝ) := 2-u/4-3*u/2*log u+u/2*(log u)^2+11/(12*u)

def K (u : ℝ) := u + u*I u/M

def s (Y : ℕ) (z : ℝ) := log (Y:ℝ)/log z

def f₀ (t : ℝ) := 2*E*log (t-1)/t

def F (t : ℝ) := 2*E/t

/-- 式 (1626)。同一对 δ、z₀ 适用于全部区间长度和指定余数。 -/
def Theorem199 : Prop :=
  ∀ u : ℝ, 2 ≤ u → u < 3 → ∀ ε : ℝ, 0 < ε →
    ∃ δ z₀ : ℝ, 0 < δ ∧ 1 < z₀ ∧
    ∀ z : ℝ, z₀ ≤ z → ∀ Y : ℕ, |s Y z - 2| < δ → ∀ A : ℕ → ℤ,
      V z * f₀ (s Y z) + (K u - ε) * log (log z)/(log z)^2 ≤ (N Y z A:ℝ)/Y ∧
      (N Y z A:ℝ)/Y ≤ V z * F (s Y z) - (K u - ε) * log (log z)/(2*(log z)^2)

def w (z : ℝ) := log z / (log (log z))^2
def B (z : ℝ) := log z / log (w z)
def r (u a : ℝ) (Y : ℕ) (z : ℝ) := log (Y:ℝ) / log (w z) + u - a
def x (v : ℝ) (p : ℕ) := log p / log v

/-- up 为真表示上界，假表示下界。P 的递归参数是当前尚可用的素数集合。 -/
def P (u v : ℝ) (up : Bool) (t : ℝ) (primes : Finset ℕ) : ℝ :=
  1 - ∑ p ∈ primes.attach,
    if up = true → max (2*x v p) (x v p+u) ≤ t-x v p then
      P u v (!up) (t-x v p) (primes.filter fun q => q < p.val) / (p.val:ℝ)
    else 0
termination_by primes.card
decreasing_by
  apply Finset.card_lt_card
  exact ⟨Finset.filter_subset _ _,fun h => lt_irrefl p.val (Finset.mem_filter.mp (h p.property)).2⟩

def root (u : ℝ) (up : Bool) (a : ℝ) (Y : ℕ) (z : ℝ) :=
  P u (w z) up (r u a Y z) (Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w z⌋₊)

def σ (up : Bool) : ℝ := if up then -1 else 1

def f (up : Bool) : ℝ → ℝ := if up then F else f₀

def φ (up : Bool) (t : ℝ) := σ up * t^2 * deriv (f up) t

def error (u : ℝ) (up : Bool) (a : ℝ) (Y : ℕ) (z : ℝ) :=
  let t := r u a Y z / B z
  root u up a Y z - V z / V (w z) * f up t -
    σ up * φ up t / (r u a Y z)^2 * (u * I u / M)

/-- 原式 (1631) 的两行。下极限取扩展实数值，以允许趋于正无穷。 -/
def Lemma200 : Prop :=
  ∀ u : ℝ, 2 ≤ u → u < 3 → ∀ up : Bool, ∀ a : ℝ, 0 < a → a ≤ 1/100 →
    ∀ (Z : ℕ → ℝ) (Y : ℕ → ℕ), Tendsto Z atTop atTop →
      Tendsto (fun n => s (Y n) (Z n)) atTop (𝓝 2) →
    Tendsto (fun n => (B (Z n))^2 * error u up a (Y n) (Z n)) atTop (𝓝 0) ∧
    0 ≤ liminf (fun n => ⨅ A : ℕ → ℤ,
      ((σ up * (B (Z n))^2 * ((N (Y n) (Z n) A:ℝ) / ((Y n:ℝ)*V (w (Z n))) -
        root u up a (Y n) (Z n)) : ℝ) : EReal)) atTop

end
end JacobsthalResearch.Paper
