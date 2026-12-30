## 归纳类型的策略 {#tactics-for-inductive-types}

归纳类型在 Lean 中有最根本的重要性，因此设计了一些方便使用的策略，这里讲几种。

`cases` 策略适用于归纳定义类型的元素，正如其名称所示：它根据每个可能的构造子分解元素。 在其最基本的形式中，它被应用于局部环境中的元素 `x`。然后，它将目标归约为 `x` 被每个构造子所取代的情况。

```lean
example (p : Nat → Prop)
    (hz : p 0) (hs : ∀ n, p (Nat.succ n)) :
    ∀ n, p n := by
  intro n
  cases n
  . exact hz
  . apply hs
```

在第一个分支中，证明状态是：

在第二个分支中，它是：

还有一些额外的修饰功能。首先，`cases` 允许你使用 `with` 子句来选择每个选项的名称。 例如在下一个例子中，我们为 `succ` 的参数选择 `m` 这个名字，这样第二个情况就指的是 `succ m`。 更重要的是，cases 策略将检测局部环境中任何依赖于目标变量的项目。它将这些元素还原，进行拆分，并重新引入它们。 在下面的例子中，注意假设 `h : n ≠ 0` 在第一个分支中变成 `h : 0 ≠ 0`，在第二个分支中变成 `h : m + 1 ≠ 0`。

```lean
open Nat

example (n : Nat) (h : n ≠ 0) : succ (pred n) = n := by
  cases n with
  | zero =>
    apply absurd rfl h
  | succ m =>
    rfl
```

注意 `cases` 可以用来产生数据，也可以用来证明命题。

```lean
def f (n : Nat) : Nat := by
  cases n; exact 3; exact 7

example : f 0 = 3 := rfl
example : f 5 = 7 := rfl
```

再一次，cases 将还原、拆分，然后在上下文中重新引入依赖关系。

```lean
def Tuple (α : Type) (n : Nat) :=
  { as : List α // as.length = n }

def f {n : Nat} (t : Tuple α n) : Nat := by
  cases n; exact 3; exact 7

def myTuple : Tuple Nat 3 :=
  ⟨[0, 1, 2], rfl⟩

example : f myTuple = 7 :=
  rfl
```

这是一个有多个带参数构造子的例子。

```lean
inductive Foo where
  | bar1 : Nat → Nat → Foo
  | bar2 : Nat → Nat → Nat → Foo

def silly (x : Foo) : Nat := by
  cases x with
  | bar1 a b => exact b
  | bar2 c d e => exact e
```

每个构造子的选项不需要按照构造子声明的顺序来解决。

```lean
inductive Foo where
  | bar1 : Nat → Nat → Foo
  | bar2 : Nat → Nat → Nat → Foo
------
def silly (x : Foo) : Nat := by
  cases x with
  | bar2 c d e => exact e
  | bar1 a b => exact b
```

`with` 的语法对于编写结构化证明很方便。 Lean 还提供了一个补充的 `case` 策略，它允许你专注于目标并分配变量名。

```lean
inductive Foo where
  | bar1 : Nat → Nat → Foo
  | bar2 : Nat → Nat → Nat → Foo
------
def silly (x : Foo) : Nat := by
  cases x
  case bar1 a b => exact b
  case bar2 c d e => exact e
```

`case` 策略很聪明，它会将构造子匹配到适当的目标。例如，我们可以按相反的顺序填充上面的目标：

```lean
inductive Foo where
  | bar1 : Nat → Nat → Foo
  | bar2 : Nat → Nat → Nat → Foo
------
def silly (x : Foo) : Nat := by
  cases x
  case bar2 c d e => exact e
  case bar1 a b => exact b
```

你也可以对任意表达式使用 `cases`。假设该表达式出现在目标中，cases 策略将对该表达式进行泛化， 引入结果的全称量化变量，并对其进行分情况讨论。

```lean
open Nat

example (p : Nat → Prop) (hz : p 0) (hs : ∀ n, p (succ n)) (m k : Nat)
        : p (m + 3 * k) := by
  cases m + 3 * k
  exact hz   -- goal is p 0
  apply hs   -- goal is a : Nat ⊢ p (succ a)
```

可以将其理解为“根据 `m + 3 * k` 是零还是某个数的后继来进行分情况讨论”。结果在功能上等同于以下内容：

```lean
open Nat

example (p : Nat → Prop) (hz : p 0) (hs : ∀ n, p (succ n)) (m k : Nat)
        : p (m + 3 * k) := by
  generalize m + 3 * k = n
  cases n
  exact hz
  apply hs
```

注意，表达式 `m + 3 * k` 被 `generalize` 擦除了；重要的是它是否为 `0` 或 `n✝ + 1` 的形式。 这种形式的 `cases` *不会* 还原任何也提到方程中表达式（在本例中为 `m + 3 * k`）的假设。 如果这样的项出现在假设中，并且你也想对其进行泛化，你需要显式地 `revert` 它。

如果你进行分情况讨论的表达式没有出现在目标中，`cases` 策略会使用 `have` 将表达式的类型放入上下文中。 这是一个例子：

```lean
example (p : Prop) (m n : Nat)
        (h₁ : m < n → p) (h₂ : m ≥ n → p) : p := by
  cases Nat.lt_or_ge m n
  case inl hlt => exact h₁ hlt
  case inr hge => exact h₂ hge
```

定理 `Nat.lt_or_ge m n` 说 `m < n`` ∨ ``m ≥ n`，很自然地可以将上面的证明看作是针对这两种情况进行拆分。 在第一个分支中，我们有假设 `hlt : m < n`，在第二个分支中，我们有假设 `hge : m ≥ n`。 上面的证明在功能上等同于以下内容：

```lean
example (p : Prop) (m n : Nat)
        (h₁ : m < n → p) (h₂ : m ≥ n → p) : p := by
  have h : m < n ∨ m ≥ n := Nat.lt_or_ge m n
  cases h
  case inl hlt => exact h₁ hlt
  case inr hge => exact h₂ hge
```

在前两行之后，我们有 `h : m < n ∨ m ≥ n` 作为假设，我们只是对其进行分情况讨论。

这是另一个例子，我们利用自然数相等的可判定性来对 `m = n` 和 `m ≠ n` 的情况进行拆分。

```lean
#check Nat.sub_self

example (m n : Nat) : m - n = 0 ∨ m ≠ n := by
  cases Decidable.em (m = n) with
  | inl heq => rw [heq]; apply Or.inl; exact Nat.sub_self n
  | inr hne => apply Or.inr; exact hne
```

请记住，如果你 `open``Classical`，你可以对任何命题使用排中律。 但是使用类型类推断（参见 类型类），Lean 实际上可以找到相关的判定过程， 这意味着你可以在可计算函数中使用情况拆分。

就像 `cases` 策略可以用来进行分情况证明一样，`induction` 策略可以用来进行归纳证明。 语法与 `cases` 类似，只是参数只能是局部上下文中的项。这是一个例子：

```lean
namespace Hidden
------
theorem zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, ih]
-------
end Hidden
```

与 `cases` 一样，我们可以使用 `case` 策略来代替 `with`。

```lean
namespace Hidden
------
theorem zero_add (n : Nat) : 0 + n = n := by
  induction n
  case zero => rfl
  case succ n ih => rw [Nat.add_succ, ih]
-------
end Hidden
```

这里还有一些额外的例子：

```lean
Nat.mod.inductionOn
  {motive : Nat → Nat → Sort u}
  (x y  : Nat)
  (ind  : ∀ x y, 0 < y ∧ y ≤ x → motive (x - y) y → motive x y)
  (base : ∀ x y, ¬(0 < y ∧ y ≤ x) → motive x y) :
  motive x y
```

```lean
example (x : Nat) {y : Nat} (h : y > 0) : x % y < y := by
  induction x, y using Nat.mod.inductionOn with
  | ind x y h₁ ih =>
    rw [Nat.mod_eq_sub_mod h₁.2]
    exact ih h
  | base x y h₁ =>
    have : ¬ 0 < y ∨ ¬ y ≤ x := Iff.mp (Decidable.not_and_iff_or_not ..) h₁
    match this with
    | Or.inl h₁ => exact absurd h h₁
    | Or.inr h₁ =>
      have hgt : y > x := Nat.gt_of_not_le h₁
      rw [← Nat.mod_eq_of_lt hgt] at hgt
      assumption
```

你也可以在策略中使用 `match` 符号：

```lean
example : p ∨ q → q ∨ p := by
  intro h
  match h with
  | Or.inl _  => apply Or.inr; assumption
  | Or.inr h2 => apply Or.inl; exact h2
```

为了方便起见，模式匹配已集成到诸如 `intro` 和 `funext` 之类的策略中。

```lean
example : s ∧ q ∧ r → p ∧ r → q ∧ p := by
  intro ⟨_, ⟨hq, _⟩⟩ ⟨hp, _⟩
  exact ⟨hq, hp⟩

example :
    (fun (x : Nat × Nat) (y : Nat × Nat) => x.1 + y.2)
    =
    (fun (x : Nat × Nat) (z : Nat × Nat) => z.2 + x.1) := by
  funext (a, b) (c, d)
  show a + d = d + a
  rw [Nat.add_comm]
```

我们用最后一个旨在促进归纳类型工作的策略来结束本节，即 `injection` 策略。 根据设计，归纳类型的元素是自由生成的，也就是说，构造子是单射的并且具有不相交的值域。 `injection` 策略旨在利用这一事实：

```lean
open Nat

example (m n k : Nat) (h : succ (succ m) = succ (succ n))
        : n + k = m + k := by
  injection h with h'
  injection h' with h''
  rw [h'']
```

该策略的第一个实例将 `h' : m.succ = n.succ` 添加到上下文中，第二个实例添加 `h'' : m = n`。

`injection` 策略还会检测当不同的构造子被设为相等时产生的矛盾，并使用它们来关闭目标。

```lean
open Nat

example (m n : Nat) (h : succ m = 0) : n = n + 7 := by
  injection h

example (m n : Nat) (h : succ m = 0) : n = n + 7 := by
  contradiction

example (h : 7 = 4) : False := by
  contradiction
```

如第二个例子所示，`contradiction` 策略也会检测这种形式的矛盾。
