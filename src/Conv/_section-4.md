## 转换模式中的其他策略 {#other-tactics-inside-conversion-mode}

- `arg`` i` 进入一个应用的第 `i` 个非依赖显式参数。

  ```lean
  example (a b c : Nat) : a * (b * c) = a * (c * b) := by
    conv =>
      lhs
      arg 2
      rw [Nat.mul_comm]
  ```

- `args` 是 `congr` 的替代名称。

- `simp` 将简化器应用于当前目标。它支持常规策略模式中的相同选项。

    ```lean
    def f (x : Nat) :=
      if x > 0 then x + 1 else x + 2

    example (g : Nat → Nat)
        (h₁ : g x = x + 1) (h₂ : x > 0) :
        g x = f x := by
      conv =>
        rhs
        simp [f, h₂]
      exact h₁
    ```

- `enter`` [1, x, 2, y]` 使用给定参数迭代 `arg` 和 `intro`。

- `done` 如果有未解决的目标则失败。

- `trace_state` 显示当前策略状态。

- `whnf` 将项置于弱首范式（weak head normal form）。

- `tactic`` => <tactic sequence>` 回到常规策略模式。这对于解决 `conv` 模式不支持的目标，以及应用自定义的一致性和扩展性引理很有用。

  ```lean
  example (g : Nat → Nat → Nat)
          (h₁ : ∀ x, x ≠ 0 → g x x = 1)
          (h₂ : x ≠ 0)
          : g x x + x = 1 + x := by
    conv =>
      lhs
  --  ^    PROOF_STATE: convTac1
      arg 1
  --  ^    PROOF_STATE: convTac2
      rw [h₁]
      . skip
      . tactic =>
    --  ^    PROOF_STATE: convTac4
         exact h₂
  ```

- `apply`` <term>` 是 `tactic`` => apply <term>` 的语法糖。

  ```lean
  example (g : Nat → Nat → Nat)
          (h₁ : ∀ x, x ≠ 0 → g x x = 1)
          (h₂ : x ≠ 0)
          : g x x + x = 1 + x := by
    conv =>
      lhs
      arg 1
      rw [h₁]
      . skip
      . apply h₂
  ```
