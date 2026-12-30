## 基本策略 {#basic-tactics}

除了 `apply` 和 `exact` 之外，另一个有用的策略是 `intro`， 它引入了一个假设。下面是我们在前一章中证明的命题逻辑中的一个等价性的例子，现在用策略来证明。

```lean
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro h
    apply Or.elim (And.right h)
    . intro hq
      apply Or.inl
      apply And.intro
      . exact And.left h
      . exact hq
    . intro hr
      apply Or.inr
      apply And.intro
      . exact And.left h
      . exact hr
  . intro h
    apply Or.elim h
    . intro hpq
      apply And.intro
      . exact And.left hpq
      . apply Or.inl
        exact And.right hpq
    . intro hpr
      apply And.intro
      . exact And.left hpr
      . apply Or.inr
        exact And.right hpr
```

`intro` 命令可以更普遍地用于引入任何类型的变量：

```lean
example (α : Type) : α → α := by
  intro a
  exact a

example (α : Type) : ∀ x : α, x = x := by
  intro x
  exact Eq.refl x
```

你可以同时引入好几个变量：

```lean
example : ∀ a b c : Nat, a = b → a = c → c = b := by
  intro a b c h₁ h₂
  exact Eq.trans (Eq.symm h₂) h₁
```

由于 `apply` 策略是一个用于交互式构造函数应用的命令，`intro` 策略是一个用于交互式构造函数抽象的命令 （即 `fun x => e` 形式的项）。 与 lambda 抽象符号一样， `intro` 策略允许我们使用隐式的 `match`。

```lean
example (p q : α → Prop) : (∃ x, p x ∧ q x) → ∃ x, q x ∧ p x := by
  intro ⟨w, hpw, hqw⟩
  exact ⟨w, hqw, hpw⟩
```

就像 `match` 表达式一样，你也可以提供多个选项。

```lean
example (p q : α → Prop) : (∃ x, p x ∨ q x) → ∃ x, q x ∨ p x := by
  intro
  | ⟨w, Or.inl h⟩ => exact ⟨w, Or.inr h⟩
  | ⟨w, Or.inr h⟩ => exact ⟨w, Or.inl h⟩
```

`intros` 策略可以在没有任何参数的情况下使用，在这种情况下，它选择名字并尽可能多地引入变量。 稍后你会看到一个例子。

`assumption` 策略在当前目标的背景下查看假设，如果有一个与结论相匹配的假设，它就会应用这个假设。

```lean
variable (x y z w : Nat)

example (h₁ : x = y) (h₂ : y = z) (h₃ : z = w) : x = w := by
  apply Eq.trans h₁
  apply Eq.trans h₂
  assumption   -- applied h₃
```

若有必要，它会在结论中统一元变量：

```lean
variable (x y z w : Nat)

example (h₁ : x = y) (h₂ : y = z) (h₃ : z = w) : x = w := by
  apply Eq.trans
  assumption      -- solves x = ?b with h₁
  apply Eq.trans
  assumption      -- solves y = ?h₂.b with h₂
  assumption      -- solves z = w with h₃
```

下面的例子使用 `intros` 命令来自动引入三个变量和两个假设：

```lean
example : ∀ a b c : Nat, a = b → a = c → c = b := by
  intros
  apply Eq.trans
  apply Eq.symm
  assumption
  assumption
```

请注意，由 Lean 自动生成的名称在默认情况下是不可访问的。其动机是为了确保你的策略证明不依赖于自动生成的名字， 并因此而更加稳健。然而，你可以使用组合器 `unhygienic` 来禁用这一限制。

```lean
example : ∀ a b c : Nat, a = b → a = c → c = b := by unhygienic
  intros
  apply Eq.trans
  apply Eq.symm
  exact a_2
  exact a_1
```

你也可以使用 `rename_i` 策略来重命名你的上下文中最近的不能访问的名字。在下面的例子中， 策略 `rename_i h1 _ h2` 在你的上下文中重命名了三个假设中的两个。

```lean
example : ∀ a b c d : Nat, a = b → a = d → a = c → c = b := by
  intros
  rename_i h1 _ h2
  apply Eq.trans
  apply Eq.symm
  exact h2
  exact h1
```

`rfl` 策略解决那些应用于定义上相等的参数的自反关系的目标。 相等是自反的：

```lean
example (y : Nat) : (fun x : Nat => 0) y = 0 := by
  rfl
```

`repeat` 组合器可以多次使用一个策略：

```lean
example : ∀ a b c : Nat, a = b → a = c → c = b := by
  intros
  apply Eq.trans
  apply Eq.symm
  repeat assumption
```

另一个有时很有用的策略是 `revert` 策略，从某种意义上说，它是对 `intro` 的逆：

```lean
example (x : Nat) : x = x := by
  revert x
  intro y
  rfl
```

在 `revert x` 之后，证明状态是：

在 `intro y` 之后，它是：

将一个假设还原到目标中会产生一个蕴含：

```lean
example (x y : Nat) (h : x = y) : y = x := by
  revert h
  intro h₁
  -- goal is x y : Nat, h₁ : x = y ⊢ y = x
  apply Eq.symm
  assumption
```

在 `revert h` 之后，证明状态是：

在 `intro h₁` 之后，它是：

但是 `revert` 更聪明，因为它不仅会还原上下文中的一个元素，还会还原上下文中所有依赖它的后续元素。 例如，在上面的例子中，还原 `x` 会带来 `h`。

```lean
example (x y : Nat) (h : x = y) : y = x := by
  revert x
  intros
  apply Eq.symm
  assumption
```

在 `revert x` 之后，目标是：

你还可以一次性还原多个元素：

```lean
example (x y : Nat) (h : x = y) : y = x := by
  revert x y
  intros
  apply Eq.symm
  assumption
```

在 `revert x y` 之后，目标是：

你只能 `revert` 局部环境中的一个元素，也就是一个局部变量或假设。 但是你可以使用 `generalize` 策略将目标中的任意表达式替换为新的变量：

```lean
example : 3 = 3 := by
  generalize 3 = x
  revert x
  intro y
  rfl
```

特别地，在 `generalize` 之后，目标是

上述符号的记忆法是，你通过将 `3` 设定为任意变量 `x` 来泛化目标。 要注意：不是每一个泛化都能保留目标的有效性。这里，`generalize` 用一个无法证明的目标取代了一个可以用 `rfl` 证明的目标：

```lean
example : 2 + 3 = 5 := by
  generalize 3 = x
  sorry
```

在这个例子中，`sorry` 策略是 `sorry` 证明项的类似物。它关闭了当前的目标， 产生了通常的警告：使用了 `sorry`。为了保持之前目标的有效性，`generalize` 策略允许我们记录 `3` 已经被 `x` 所取代的事实。你所需要做的就是提供一个标签， `generalize` 使用它来存储局部上下文中的赋值：

```lean
example : 2 + 3 = 5 := by
  generalize h : 3 = x
  rw [← h]
```

在 `generalize h : 3 = x` 之后，`h` 是 `3 = x` 的证明：

这里重写策略 `rw` 使用 `h` 再次将 `x` 替换为 `3`。 `rw` 策略下文将继续讨论。
