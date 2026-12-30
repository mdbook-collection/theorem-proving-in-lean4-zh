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
