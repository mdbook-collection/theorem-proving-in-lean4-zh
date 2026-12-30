# 转换策略模式 {#conv}

在策略块中，可以使用关键字 `conv` 进入 *转换模式*。这种模式允许在假设和目标内部，甚至在函数抽象和依赖箭头内部移动，以应用重写或简化步骤。

## 基本导航和重写 {#basic-navigation-and-rewriting}

作为第一个例子，让我们证明 `(a b c : Nat) : a * (b * c) = a * (c * b)`（本段中的例子有些刻意设计，因为其他策略可以立即完成它们）。首次简单的尝试是进入策略模式并尝试 `rw [Nat.mul_comm]`。但这将目标转化为 `b * c * a = a * (c * b)`，因为它作用于项中出现的第一个乘法。有几种方法可以解决这个问题，其中一个方法是使用更精确的工具：转换模式。下面的代码块显示了每行之后的当前目标。

```lean
#guard_msgs (drop all) in
example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  rw [Nat.mul_comm]

example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv =>
    lhs
    congr
    rfl
    rw [Nat.mul_comm]
```

上面这段涉及三个导航指令：

- `lhs` 导航到关系（此处是等式）左边。同理 `rhs` 导航到右边。
- `congr` 创建与当前头函数的（非依赖的和显式的）参数数量一样多的目标（此处的头函数是乘法）。
- `rfl` 使用自反性关闭目标。

一旦到达相关目标，我们就可以像在普通策略模式中一样使用 `rw`。

使用转换模式的第二个主要原因是在约束器下重写。假设我们想证明 `(fun x : Nat => 0 + x) = (fun x => x)`。首次简单的尝试是进入策略模式并尝试 `rw [Nat.zero_add]`。但这会失败并报错：

```text
error: tactic 'rewrite' failed, did not find instance of the pattern
       in the target expression
  0 + ?n
⊢ (fun x => 0 + x) = fun x => x

```

解决方案为：

```lean
example : (fun x : Nat => 0 + x) = (fun x => x) :=  by
  conv =>
    lhs
    intro x
    rw [Nat.zero_add]
```

其中 `intro x` 是导航命令，它进入了 `fun` 约束器。这个例子有点刻意，你也可以这样做：

```lean
example : (fun x : Nat => 0 + x) = (fun x => x) := by
  funext x; rw [Nat.zero_add]
```

或者这样：

```lean
example : (fun x : Nat => 0 + x) = (fun x => x) := by
  simp
```

`conv` 也可以用 `conv at`` h` 从局部上下文重写一个假设 `h`。

## 模式匹配 {#pattern-matching-conv}

使用上面的命令进行导航可能很繁琐。可以使用下面的模式匹配来简化它：

```lean
example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv in b * c =>
    rw [Nat.mul_comm]
```

这是下面代码的语法糖：

```lean
example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv =>
    pattern b * c
    rw [Nat.mul_comm]
```

当然也可以用通配符：

```lean
example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv in _ * c => rw [Nat.mul_comm]
```

## 结构化转换策略 {#structuring-conversion-tactics}

大括号和 `.` 也可以在 `conv` 模式下用于结构化策略：

```lean
example (a b c : Nat) : (0 + a) * (b * c) = a * (c * b) := by
  conv =>
    lhs
    congr
    . rw [Nat.zero_add]
    . rw [Nat.mul_comm]
```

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
