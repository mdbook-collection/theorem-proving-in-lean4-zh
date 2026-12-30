## 使用简化器 {#using-the-simplifier}

虽然 `rw` 被设计成操作目标的“手术刀”，但简化器（Simplifier）提供了一种更强大的自动化形式。 Lean 库中的许多恒等式都被标记了 `[simp]` 属性，而 `simp` 策略使用它们来迭代地重写表达式中的子项。

```lean
example (x y z : Nat) : (x + 0) * (0 + y * 1 + z * 0) = x * y := by
  simp

example (x y z : Nat) (p : Nat → Prop) (h : p (x * y))
        : p ((x + 0) * (0 + y * 1 + z * 0)) := by
  simp; assumption
```

在第一个例子中，目标中等式的左手边使用涉及 0 和 1 的常用恒等式进行简化，将目标归约为 `x * y``=``x * y`。 在那一点上，`simp` 应用自反性来完成它. 在第二个例子中，`simp` 将目标归约为 `p (x * y)`，此时假设 `h` 完成了它。 下面是更多关于列表的例子：

```lean
open List

example (xs : List Nat)
        : reverse (xs ++ [1, 2, 3]) = [3, 2, 1] ++ reverse xs := by
  simp

example (xs ys : List α)
        : length (reverse (xs ++ ys)) = length xs + length ys := by
  simp [Nat.add_comm]
```

与 `rw` 一样，你可以使用关键字 `at` 来简化一个假设：

```lean
example (x y z : Nat) (p : Nat → Prop)
        (h : p ((x + 0) * (0 + y * 1 + z * 0))) : p (x * y) := by
  simp at h; assumption
```

此外，你可以使用“通配符”星号来简化所有的假设和目标：

```lean
attribute [local simp] Nat.mul_comm Nat.mul_assoc Nat.mul_left_comm
attribute [local simp] Nat.add_assoc Nat.add_comm Nat.add_left_comm

example (w x y z : Nat) (p : Nat → Prop)
        (h : p (x * y + z * w * x)) : p (x * w * z + y * x) := by
  simp at *; assumption

example (x y z : Nat) (p : Nat → Prop)
        (h₁ : p (1 * x + y)) (h₂ : p (x * z * 1))
        : p (y + 0 + x) ∧ p (z * x) := by
  simp at * <;> constructor <;> assumption
```

对于可交换和可结合的操作，如自然数上的乘法，简化器使用这两个事实来重写表达式，以及 *左交换律（Left commutativity）*。 在乘法的情况下，后者表示如下：`x * (y * z) = y * (x * z)`。 `local` 修饰符告诉简化器在当前文件（或章节或命名空间，视情况而定）中使用这些规则。 看起来交换律和左交换律是有问题的，因为重复应用其中任何一个都会导致循环。 但简化器会检测置换其参数的恒等式，并使用一种被称为 *有序重写（Ordered rewriting）* 的技术。 这意味着系统维持着项的内部排序，并且只有在这样做会降低排序的情况下才应用恒等式。 有了上面提到的三个恒等式，其效果是表达式中的所有括号都向右结合，并且表达式以一种规范的（虽然有些随意）方式排序。 在结合律和交换律下等价的两个表达式会被重写为相同的规范形式。

```lean
attribute [local simp] Nat.mul_comm Nat.mul_assoc Nat.mul_left_comm
attribute [local simp] Nat.add_assoc Nat.add_comm Nat.add_left_comm
------
example (w x y z : Nat) (p : Nat → Prop)
        : x * y + z * w * x = x * w * z + y * x := by
  simp

example (w x y z : Nat) (p : Nat → Prop)
        (h : p (x * y + z * w * x)) : p (x * w * z + y * x) := by
  simp; simp at h; assumption
```

与 `rw` 一样，你可以向 `simp` 发送一个要使用的列表， 包括一般的引理、局部假设、要展开的定义和复合表达式。 `simp` 策略也能识别 `rewrite` 所能识别的 `←t` 语法。 在任何情况下，额外的规则都会被添加到用于简化项的恒等式集合中。

```lean
def f (m n : Nat) : Nat :=
  m + n + m

example {m n : Nat} (h : n = 1) (h' : 0 = m) : (f m n) = n := by
  simp [h, ←h', f]
```

一个常见的习惯用法是使用局部假设来简化目标：

```lean
variable (k : Nat) (f : Nat → Nat)

example (h₁ : f 0 = 0) (h₂ : k = 0) : f k = 0 := by
  simp [h₁, h₂]
```

为了在简化时使用局部上下文中存在的所有假设，我们可以使用通配符 `*`：

```lean
variable (k : Nat) (f : Nat → Nat)

example (h₁ : f 0 = 0) (h₂ : k = 0) : f k = 0 := by
  simp [*]
```

这里有另一个例子：

```lean
example (u w x y z : Nat) (h₁ : x = y + z) (h₂ : w = u + x)
        : w = z + y + u := by
  simp [*, Nat.add_comm]
```

简化器也会做命题重写。例如，使用假设 `p`， 它将 `p ∧ q` 重写为 `q`， 将 `p ∨ q` 重写为 `True`，然后它平凡地证明了这一点。 迭代这样的重写会产生非平凡的命题推理。

```lean
example (p q : Prop) (hp : p) : p ∧ q ↔ q := by
  simp [*]

example (p q : Prop) (hp : p) : p ∨ q := by
  simp [*]

example (p q r : Prop) (hp : p) (hq : q) : p ∧ (q ∨ r) := by
  simp [*]
```

下一个例子简化了所有的假设，然后用它们来证明目标。

```lean
set_option linter.unusedVariables false
------
example (u w x x' y y' z : Nat) (p : Nat → Prop)
        (h₁ : x + 0 = x') (h₂ : y + 0 = y')
        : x + y + 0 = x' + y' := by
  simp at *
  simp [*]
```

使简化器特别有用的一点是，它的能力可以随着库的发展而增长。 例如，假设我们定义了一个列表操作，通过附加其反转来使其输入对称：

```lean
def mk_symm (xs : List α) :=
  xs ++ xs.reverse
```

那么对于任何列表 `xs`，`(mk_symm xs).reverse` 等于 `mk_symm xs`， 这可以通过展开定义轻松证明：

```lean
def mk_symm (xs : List α) :=
 xs ++ xs.reverse
------
theorem reverse_mk_symm (xs : List α)
        : (mk_symm xs).reverse = mk_symm xs := by
  simp [mk_symm]
```

我们现在可以用这个定理来证明新的结果：

```lean
def mk_symm (xs : List α) :=
 xs ++ xs.reverse
theorem reverse_mk_symm (xs : List α)
       : (mk_symm xs).reverse = mk_symm xs := by
 simp [mk_symm]
------
example (xs ys : List Nat)
        : (xs ++ mk_symm ys).reverse = mk_symm ys ++ xs.reverse := by
  simp [reverse_mk_symm]

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p (mk_symm ys ++ xs.reverse) := by
  simp [reverse_mk_symm] at h; assumption
```

但是使用 `reverse_mk_symm` 通常是正确的做法，如果用户不必显式地调用它，那就更好了。 你可以在定义定理时将其标记为简化规则来实现：

```lean
def mk_symm (xs : List α) :=
 xs ++ xs.reverse
------
@[simp] theorem reverse_mk_symm (xs : List α)
        : (mk_symm xs).reverse = mk_symm xs := by
  simp [mk_symm]

example (xs ys : List Nat)
        : (xs ++ mk_symm ys).reverse = mk_symm ys ++ xs.reverse := by
  simp

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p (mk_symm ys ++ xs.reverse) := by
  simp at h; assumption
```

符号 `@[simp]` 声明 `reverse_mk_symm` 具有 `[simp]` 属性，可以更明确地拼写出来：

```lean
def mk_symm (xs : List α) :=
 xs ++ xs.reverse
------
theorem reverse_mk_symm (xs : List α)
        : (mk_symm xs).reverse = mk_symm xs := by
  simp [mk_symm]

attribute [simp] reverse_mk_symm

example (xs ys : List Nat)
        : (xs ++ mk_symm ys).reverse = mk_symm ys ++ xs.reverse := by
  simp

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p (mk_symm ys ++ xs.reverse) := by
  simp at h; assumption
```

该属性也可以在定理声明后的任何时间应用：

```lean
def mk_symm (xs : List α) :=
 xs ++ xs.reverse
------
theorem reverse_mk_symm (xs : List α)
        : (mk_symm xs).reverse = mk_symm xs := by
  simp [mk_symm]

example (xs ys : List Nat)
        : (xs ++ mk_symm ys).reverse = mk_symm ys ++ xs.reverse := by
  simp [reverse_mk_symm]

attribute [simp] reverse_mk_symm

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p (mk_symm ys ++ xs.reverse) := by
  simp at h; assumption
```

然而，一旦应用了该属性，就没有办法永久地删除它；它在任何导入了分配该属性的文件中都会持续存在。 正如我们将在 属性 中进一步讨论的那样， 我们可以使用 `local` 修饰符将属性的范围限制在当前文件或章节中：

```lean
def mk_symm (xs : List α) :=
 xs ++ xs.reverse
------
theorem reverse_mk_symm (xs : List α)
        : (mk_symm xs).reverse = mk_symm xs := by
  simp [mk_symm]

section
attribute [local simp] reverse_mk_symm

example (xs ys : List Nat)
        : (xs ++ mk_symm ys).reverse = mk_symm ys ++ xs.reverse := by
  simp

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p (mk_symm ys ++ xs.reverse) := by
  simp at h; assumption
end
```

在 section 之外，化简器默认将不再使用 `reverse_mk_symm`。

注意，我们讨论过的各种 `simp` 选项，即给出显式的规则列表，以及使用 `at` 指定位置，可以组合使用，但它们列出的顺序是固定的。 你可以在编辑器中通过将光标放在 `simp` 标识符上，查看与其关联的文档字符串，从而看到正确的顺序。

```lean
def mk_symm (xs : List α) :=
  xs ++ xs.reverse
@[simp] theorem reverse_mk_symm (xs : List α)
        : (mk_symm xs).reverse = mk_symm xs := by
  simp [mk_symm]

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p (mk_symm ys ++ xs.reverse) := by
  simp at h; assumption

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p ((mk_symm ys).reverse ++ xs.reverse) := by
  simp [-reverse_mk_symm] at h; assumption

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p ((mk_symm ys).reverse ++ xs.reverse) := by
  simp only [List.reverse_append] at h; assumption
```

`simp` 策略有许多配置选项。例如，我们可以按如下方式启用上下文相关的化简：

```lean
example : if x = 0 then y + x = y else x ≠ 0 := by
  simp +contextual
```

使用 `+contextual` 时，`simp` 策略在化简 `y + x = y` 时会使用 `x = 0` 这一事实， 而在化简另一个分支时会使用 `x ≠ 0`。这里有另一个例子：

```lean
example : ∀ (x : Nat) (h : x = 0), y + x = y := by
  simp +contextual
```
