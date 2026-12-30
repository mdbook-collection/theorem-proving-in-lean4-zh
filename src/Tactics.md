# 证明策略 {#tactics}

在本章中，我们描述了另一种构建证明的方法，即使用 *策略（Tactic）* 。 一个证明项代表一个数学证明；策略是描述如何建立这样一个证明的命令或指令。 你可以在数学证明开始时非正式地说：“为了证明条件的必要性，展开定义，应用前面的定理，并进行简化。” 就像这些指令告诉读者如何构建证明一样，策略告诉 Lean 如何构建证明。 它们自然而然地支持增量式的证明书写，在这种写作方式中，你将分解一个证明，并一步步地实现目标。

我们将把由策略序列组成的证明描述为“策略式”（tactic-style）证明， 前几章的证明我们称为“项式”（term-style）证明。每种风格都有自己的优点和缺点。 例如，策略式证明可能更难读，因为它们要求读者预测或猜测每条指令的结果。 但它们一般更短，更容易写。此外，策略提供了一个使用 Lean 自动化的途径，因为自动化程序本身就是策略。

## 进入策略模式 {#entering-tactic-mode}

从概念上讲，陈述一个定理或引入一个 `have` 声明会产生一个目标， 即构造一个具有预期类型的项的目标。例如，下面创建的目标是构建一个类型为 `p ∧ q ∧ p` 的项， 上下文中有常量 `p q : Prop`，`hp : p` 和 `hq : q`：

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  --                                   PROOF_STATE: X      ^
  sorry
```

写成目标如下：

事实上，如果你把上面的例子中的“sorry”换成下划线，Lean 会报告说，正是这个目标没有得到解决。

通常情况下，你会通过写一个明确的项来满足这样的目标。但在任何需要项的地方， Lean 允许我们插入一个 `by <tactics>` 块，其中 `<tactics>` 是一串命令， 用分号或换行符分开。你可以用下面这种方式来证明上面的定理：

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p :=
  by apply And.intro
     exact hp
     apply And.intro
     exact hq
     exact hp
```

我们经常将 `by` 关键字放在前一行，并将上面的例子写为：

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  exact hp
  apply And.intro
  exact hq
  exact hp
```

`apply` 策略应用于一个表达式，被视为表示一个有零或多个参数的函数。 它将结论与当前目标中的表达式统一起来，并为剩余的参数创建新的目标， 只要后面的参数不依赖于它们。在上面的例子中，命令 `apply And.intro` 产生了两个子目标：

第一个目标是通过命令 `exact hp` 来实现的。`exact` 命令只是 `apply` 的一个变体， 它表示所给的表达式应该准确地填充目标。在策略证明中使用它很有益，因为它如果失败那么表明出了问题。 它也比 `apply` 更稳健，因为详译器在处理被应用的表达式时，会考虑到目标所预期的类型。 然而，在这种情况下，`apply` 也可以很好地工作。

你可以用 `#print` 命令查看所产生的证明项：

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  exact hp
  apply And.intro
  exact hq
  exact hp
------
#print test
```

你可以循序渐进地写一个策略脚本。在 VS Code 中，你可以通过按 `Ctrl` 打开一个窗口来显示信息， 然后只要光标在策略块中，该窗口就会显示当前的目标。如果证明是不完整的， 标记 `by` 会被装饰成一条红色的波浪线，错误信息中包含剩余的目标。

策略命令可以接受复合表达式，而不仅仅是单一标识符。下面是前面证明的一个简短版本：

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro hp
  exact And.intro hq hp
```

不出所料，它产生了完全相同的证明项：

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
 apply And.intro hp
 exact And.intro hq hp
------
#print test
```

应用多个策略可以通过用分号连接写在一行中。

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro hp; exact And.intro hq hp
```

可能产生多个子目标的策略通常对子目标进行标记。例如，策略 `apply And.intro` 将第一个子目标标记为 ，将第二个标记为 。在 `apply` 策略的情况下， 标签是从 `And.intro` 声明中使用的参数名称推断出来的。你可以使用符号 `case`` <tag> => <tactics>` 来结构化你的策略。下面是本章中第一个策略证明的结构化版本。

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  case left => exact hp
  case right =>
    apply And.intro
    case left => exact hq
    case right => exact hp
```

使用 `case` 标记，你也可以在  之前先解决子目标 ：

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  case right =>
    apply And.intro
    case left => exact hq
    case right => exact hp
  case left => exact hp
```

注意，Lean 将其他目标隐藏在 `case` 块内。在 `case left =>` 之后，证明状态是：

我们说 `case` 是“专注”于选定的目标。 此外，如果所选目标在 `case` 块的末尾没有完全解决， Lean 会标记一个错误。

对于简单的子目标，可能不值得使用其标签来选择一个子目标，但你可能仍然想要结构化证明。 Lean 还提供了“子弹”符号 `. <tactics>`（或 `· <tactics>`）来结构化证明：

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  . exact hp
  . apply And.intro
    . exact hq
    . exact hp
```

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

## 更多策略 {#more-tactics}

一些额外的策略对于建构和析构命题以及数据很有用。例如，当应用于形式为 `p ∨ q` 的目标时， 你可以使用 `apply Or.inl` 和 `apply Or.inr` 等策略。 反之，`cases` 策略可以用来分解一个析取：

```lean
example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h with
  | inl hp => apply Or.inr; exact hp
  | inr hq => apply Or.inl; exact hq
```

注意，该语法与 `match` 表达式中使用的语法相似。新的子目标可以按任何顺序解决：

```lean
example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h with
  | inr hq => apply Or.inl; exact hq
  | inl hp => apply Or.inr; exact hp
```

你也可以使用一个（非结构化的）`cases`，而不使用 `with`，并为每个备选情况制定一个策略：

```lean
example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h
  apply Or.inr
  assumption
  apply Or.inl
  assumption
```

（非结构化的）`cases` 在你可以用同一个策略来解决子任务时格外有用：

```lean
example (p : Prop) : p ∨ p → p := by
  intro h
  cases h
  repeat assumption
```

你也可以使用组合器 `tac1 ``<;>`` tac2`，将 `tac2` 应用于策略 `tac1` 产生的每个子目标：

```lean
example (p : Prop) : p ∨ p → p := by
  intro h
  cases h <;> assumption
```

你可以与 `.` 符号相结合使用非结构化的 `cases` 策略：

```lean
example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h
  . apply Or.inr
    assumption
  . apply Or.inl
    assumption

example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h
  case inr h =>
    apply Or.inl
    assumption
  case inl h =>
    apply Or.inr
    assumption

example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h
  case inr h =>
    apply Or.inl
    assumption
  . apply Or.inr
    assumption
```

`cases` 策略也被用来分解一个合取：

```lean
example (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  cases h with
  | intro hp hq => constructor; exact hq; exact hp
```

在这个例子中，应用 `cases` 策略后只有一个目标，`h`` : ``p ∧ q` 被一对假设取代， `hp`` : ``p` 和 `hq`` : ``q`：

`constructor` 策略应用了唯一一个合取构造子 `And.intro`。

有了这些策略，上一节的一个例子可以改写如下：

```lean
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro h
    cases h with
    | intro hp hqr =>
      cases hqr
      . apply Or.inl; constructor <;> assumption
      . apply Or.inr; constructor <;> assumption
  . intro h
    cases h with
    | inl hpq =>
      cases hpq with
      | intro hp hq =>
        constructor; exact hp; apply Or.inl; exact hq
    | inr hpr =>
      cases hpr with
      | intro hp hr =>
        constructor; exact hp; apply Or.inr; exact hr
```

你将在 归纳类型 一章中看到，这些策略是相当通用的。 `cases` 策略可以用来分解递归定义类型的任何元素；`constructor` 总是应用递归定义类型的第一个适用构造子。例如，你可以使用 `cases` 和 `constructor` 与一个存在量词：

```lean
example (p q : Nat → Prop) : (∃ x, p x) → ∃ x, p x ∨ q x := by
  intro h
  cases h with
  | intro x px => constructor; apply Or.inl; exact px
```

在这里，`constructor` 策略将存在性断言的第一个组成部分，即 `x` 的值，保留为隐式的。 它是由一个元变量表示的，这个元变量以后应该被实例化。在前面的例子中，元变量的正确值是由策略 `exact px` 决定的， 因为 `px` 的类型是 `p x`。如果你想明确指定存在量词的存在者，你可以使用 `exists` 策略来代替：

```lean
example (p q : Nat → Prop) : (∃ x, p x) → ∃ x, p x ∨ q x := by
  intro h
  cases h with
  | intro x px => exists x; apply Or.inl; exact px
```

另一个例子：

```lean
example (p q : Nat → Prop) : (∃ x, p x ∧ q x) → ∃ x, q x ∧ p x := by
  intro h
  cases h with
  | intro x hpq =>
    cases hpq with
    | intro hp hq =>
      exists x
```

这些策略既可以用在命题上，也可以用在数据上。在下面的两个例子中，它们被用来定义交换乘法和加法类型组件的函数：

```lean
def swap_pair : α × β → β × α := by
  intro p
  cases p
  constructor <;> assumption

def swap_sum : Sum α β → Sum β α := by
  intro p
  cases p
  . apply Sum.inr; assumption
  . apply Sum.inl; assumption
```

在我们为变量选择的名称之前，它们的定义与有关合取和析取的类似命题的证明是相同的。 `cases` 策略也会对自然数进行逐情况区分：

```lean
open Nat
example (P : Nat → Prop)
    (h₀ : P 0) (h₁ : ∀ n, P (succ n))
    (m : Nat) : P m := by
  cases m with
  | zero    => exact h₀
  | succ m' => exact h₁ m'
```

`cases` 策略及其同伴 `induction` 策略将在 归纳类型的策略 一节中详述。

`contradiction` 策略搜索当前目标的假设中的矛盾：

```lean
example (p q : Prop) : p ∧ ¬ p → q := by
  intro h
  cases h
  contradiction
```

你也可以在策略块中使用 `match`：

```lean
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro h
    match h with
    | ⟨_, Or.inl _⟩ =>
      apply Or.inl; constructor <;> assumption
    | ⟨_, Or.inr _⟩ =>
      apply Or.inr; constructor <;> assumption
  . intro h
    match h with
    | Or.inl ⟨hp, hq⟩ =>
      constructor; exact hp; apply Or.inl; exact hq
    | Or.inr ⟨hp, hr⟩ =>
      constructor; exact hp; apply Or.inr; exact hr
```

你可以将 `intro` 与 `match` 结合起来，然后上例就可以如下地写出：

```lean
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro
    | ⟨hp, Or.inl hq⟩ =>
      apply Or.inl; constructor <;> assumption
    | ⟨hp, Or.inr hr⟩ =>
      apply Or.inr; constructor <;> assumption
  . intro
    | Or.inl ⟨hp, hq⟩ =>
      constructor; assumption; apply Or.inl; assumption
    | Or.inr ⟨hp, hr⟩ =>
      constructor; assumption; apply Or.inr; assumption
```

## 结构化策略证明 {#structuring-tactic-proofs}

策略通常提供了建立证明的有效方法，但一长串指令会掩盖论证的结构。在这一节中，我们将描述一些有助于为策略式证明提供结构的方法，使这种证明更易读，更稳健。

Lean 的证明写作语法的一个优点是，它可以混合项式和策略式证明，并在两者之间自由转换。 例如，策略 `apply` 和 `exact` 可以传入任意的项，你可以用 `have`，`show` 等等来写这些项。 反之，当写一个任意的 Lean 项时，你总是可以通过插入一个 `by` 块来调用策略模式。下面是一个简易例子：

```lean
example (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro h
  exact
    have hp : p := h.left
    have hqr : q ∨ r := h.right
    show (p ∧ q) ∨ (p ∧ r) by
      cases hqr with
      | inl hq => exact Or.inl ⟨hp, hq⟩
      | inr hr => exact Or.inr ⟨hp, hr⟩
```

更自然一点：

```lean
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro h
    cases h.right with
    | inl hq => exact Or.inl ⟨h.left, hq⟩
    | inr hr => exact Or.inr ⟨h.left, hr⟩
  . intro h
    cases h with
    | inl hpq => exact ⟨hpq.left, Or.inl hpq.right⟩
    | inr hpr => exact ⟨hpr.left, Or.inr hpr.right⟩
```

事实上，有一个 `show` 策略，它类似于证明项中的 `show` 表达式。 它只是简单地声明即将被解决的目标的类型，同时保持策略模式。

```lean
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro h
    cases h.right with
    | inl hq =>
      show (p ∧ q) ∨ (p ∧ r)
      exact Or.inl ⟨h.left, hq⟩
    | inr hr =>
      show (p ∧ q) ∨ (p ∧ r)
      exact Or.inr ⟨h.left, hr⟩
  . intro h
    cases h with
    | inl hpq =>
      show p ∧ (q ∨ r)
      exact ⟨hpq.left, Or.inl hpq.right⟩
    | inr hpr =>
      show p ∧ (q ∨ r)
      exact ⟨hpr.left, Or.inr hpr.right⟩
```

`show` 策略其实可以被用来重写一些定义等价的目标：

```lean
example (n : Nat) : n + 1 = Nat.succ n := by
  show Nat.succ n = Nat.succ n
  rfl
```

还有一个 `have` 策略，它引入了一个新的子目标，就像写证明项时一样：

```lean
example (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro ⟨hp, hqr⟩
  show (p ∧ q) ∨ (p ∧ r)
  cases hqr with
  | inl hq =>
    have hpq : p ∧ q := And.intro hp hq
    apply Or.inl
    exact hpq
  | inr hr =>
    have hpr : p ∧ r := And.intro hp hr
    apply Or.inr
    exact hpr
```

与证明项一样，你可以省略 `have` 策略中的标签，在这种情况下，将使用默认标签 `this`：

```lean
example (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro ⟨hp, hqr⟩
  show (p ∧ q) ∨ (p ∧ r)
  cases hqr with
  | inl hq =>
    have : p ∧ q := And.intro hp hq
    apply Or.inl
    exact this
  | inr hr =>
    have : p ∧ r := And.intro hp hr
    apply Or.inr
    exact this
```

`have` 策略中的类型可以省略，所以你可以写 `have hp := h.left` 和 `have hqr := h.right`。 事实上，使用这种符号，你甚至可以省略类型和标签，在这种情况下，新的事实是用标签 `this` 引入的：

```lean
example (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro ⟨hp, hqr⟩
  cases hqr with
  | inl hq =>
    have := And.intro hp hq
    apply Or.inl; exact this
  | inr hr =>
    have := And.intro hp hr
    apply Or.inr; exact this
```

Lean 还有一个 `let` 策略，它类似于 `have` 策略，但用于引入局部定义而不是辅助事实。 它是证明项中 `let` 的策略模拟：

```lean
example : ∃ x, x + 2 = 8 := by
  let a : Nat := 3 * 2
  exists a
```

与 `have` 一样，你可以通过写 `let a := 3 * 2` 来让类型隐式。 `let` 和 `have` 的区别在于 `let` 在上下文中引入了一个局部定义， 这样局部声明的定义就可以在证明中展开。

我们已经使用 `.` 来创建嵌套的策略块。在嵌套块中，Lean 聚焦于第一个目标， 如果该目标在块结束时还没有被完全解决，就会产生一个错误。这有助于指示由一个策略引入的多个子目标的独立证明。 符号 `.` 是空格敏感的，并依靠缩进来检测策略块是否结束。或者，你可以使用大括号和分号来定义策略块：

```lean
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  { intro h;
    cases h.right;
    { show (p ∧ q) ∨ (p ∧ r);
      exact Or.inl ⟨h.left, ‹q›⟩ }
    { show (p ∧ q) ∨ (p ∧ r);
      exact Or.inr ⟨h.left, ‹r›⟩ } }
  { intro h;
    cases h;
    { show p ∧ (q ∨ r);
      rename_i hpq;
      exact ⟨hpq.left, Or.inl hpq.right⟩ }
    { show p ∧ (q ∨ r);
      rename_i hpr;
      exact ⟨hpr.left, Or.inr hpr.right⟩ } }
```

使用缩进来构造证明是很有用的：每当一个策略留下一个以上的子目标时，我们就通过将剩余的子目标封闭在块中并缩进来分离它们。 因此，如果将定理 `foo` 应用于一个单一的目标产生了四个子目标，人们会期望证明看起来像这样：

```text
  apply foo
  . <proof of first goal>
  . <proof of second goal>
  . <proof of third goal>
  . <proof of final goal>

```

或者

```text
  apply foo
  case <tag of first goal>  => <proof of first goal>
  case <tag of second goal> => <proof of second goal>
  case <tag of third goal>  => <proof of third goal>
  case <tag of final goal>  => <proof of final goal>

```

或者

```text
  apply foo
  { <proof of first goal>  }
  { <proof of second goal> }
  { <proof of third goal>  }
  { <proof of final goal>  }

```

## 策略组合子 {#tactic-combinators}

*策略组合子（Tactic combinator）* 是从旧策略形成新策略的操作。在 `by` 块中已经隐含了一个顺序组合子：

```lean
example (p q : Prop) (hp : p) : p ∨ q :=
  by apply Or.inl; assumption
```

在这里，`apply Or.inl; assumption` 在功能上等同于一个单一的策略， 它首先应用 `apply Or.inl`，然后应用 `assumption`。

在 `t₁ ``<;>`` t₂` 中，`<;>` 操作符提供了顺序操作的一个 *并行* 版本： `t₁` 被应用于当前的目标，然后 `t₂` 被应用于 *所有* 产生的子目标：

```lean
example (p q : Prop) (hp : p) (hq : q) : p ∧ q :=
  by constructor <;> assumption
```

当产生的目标可以以统一的方式完成时，或者至少当可以在所有目标上统一取得进展时，这特别有用。

`first`` | t₁ | t₂ | ... | tₙ` 应用每个 `tᵢ` 直到其中一个成功，否则失败：

```lean
example (p q : Prop) (hp : p) : p ∨ q := by
  first | apply Or.inl; assumption | apply Or.inr; assumption

example (p q : Prop) (hq : q) : p ∨ q := by
  first | apply Or.inl; assumption | apply Or.inr; assumption
```

在第一个例子中，左边的分支成功了，而在第二个例子中，右边的分支成功了。在接下来的三个例子中，同样的复合策略在每种情况下都成功了：

```lean
example (p q r : Prop) (hp : p) : p ∨ q ∨ r := by
  repeat (first | apply Or.inl; assumption | apply Or.inr | assumption)

example (p q r : Prop) (hq : q) : p ∨ q ∨ r := by
  repeat (first | apply Or.inl; assumption | apply Or.inr | assumption)

example (p q r : Prop) (hr : r) : p ∨ q ∨ r := by
  repeat (first | apply Or.inl; assumption | apply Or.inr | assumption)
```

该策略尝试立即通过 assumption 解决左边的析取项；如果失败了，它尝试聚焦于右边的析取项；如果这也不起作用，它就调用 assumption 策略。

毫无疑问，你现在已经注意到策略会失败。事实上，正是“失败”状态导致了 `first` 组合子回溯并尝试下一个策略。 `try` 组合子建立了一个总是成功的策略，尽管可能是以一种平凡的方式： `try`` t` 执行 `t` 并报告成功，即使 `t` 失败。 它等同于 `first``| t |``skip`，其中 `skip` 是一个什么都不做的策略（并且成功地做到了）。 在下一个例子中，第二个 `constructor` 在右边的合取项 `q ∧ r` 上成功了（记住析取和合取是向右结合的）， 但在第一个合取项上失败了。`try` 策略确保了顺序组合的成功：

```lean
example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  constructor <;> (try constructor) <;> assumption
```

小心：`repeat`` (``try`` t)` 将永远循环下去，因为内部策略永远不会失败。

在证明中，经常会有多个未完成的目标。并行顺序是安排将单一策略应用于多个目标的一种方式，但还有其他方式可以做到这一点。 例如，`all_goals`` t` 将 `t` 应用于所有开启的目标：

```lean
example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  constructor
  all_goals (try constructor)
  all_goals assumption
```

在这种情况下，`any_goals` 策略提供了一个更稳健的解决方案。 它类似于 `all_goals`，只是如果它的参数在至少一个目标上成功，它就成功：

```lean
example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  constructor
  any_goals constructor
  any_goals assumption
```

下面 `by` 块中的第一个策略重复地拆分合取项：

```lean
example (p q r : Prop) (hp : p) (hq : q) (hr : r) :
      p ∧ ((p ∧ q) ∧ r) ∧ (q ∧ r ∧ p) := by
  repeat (any_goals constructor)
  all_goals assumption
```

事实上，我们可以把完整的策略压缩到一行：

```lean
example (p q r : Prop) (hp : p) (hq : q) (hr : r) :
      p ∧ ((p ∧ q) ∧ r) ∧ (q ∧ r ∧ p) := by
  repeat (any_goals (first | constructor | assumption))
```

组合子 `focus`` t` 确保 `t` 只影响当前的目标，暂时将其他目标从作用域中隐藏。 所以，如果 `t` 通常只影响当前的目标，`focus`` (``all_goals`` t)` 与 `t` 有同样的效果。

## 重写 {#rewriting}

`rw` 策略和 `simp` 策略在 计算式证明 中被简要介绍过。 在这一节和下一节中，我们将更详细地讨论它们。

`rw` 策略提供了一个对目标和假设应用替换的基本机制，提供了一个方便和有效的方法来处理等式。 该策略最基本的形式是 `rw`` [t]`，其中 `t` 是一个其类型断言为等式的项。 例如，`t` 可以是上下文中的一个假设 `h : x = y`； 它可以是一个一般的引理，比如 `add_comm : ∀ x y, x + y = y + x`， 其中重写策略试图找到 `x` 和 `y` 的合适实例； 或者它可以是任何断言具体或一般方程的复合项。在下面的例子中，我们使用这种基本形式，利用一个假设来重写目标。

```lean
variable (k : Nat) (f : Nat → Nat)

example (h₁ : f 0 = 0) (h₂ : k = 0) : f k = 0 := by
  rw [h₂] -- replace k with 0
  rw [h₁] -- replace f 0 with 0
```

在上面的例子中，第一次使用 `rw` 将目标 `f k = 0` 中的 `k` 替换为 `0`。 然后，第二次将 `f 0` 替换为 `0`。该策略会自动关闭任何形式为 `t = t` 的目标。 下面是一个使用复合表达式重写的例子：

```lean
example (x y : Nat) (p : Nat → Prop) (q : Prop) (h : q → x = y)
        (h' : p y) (hq : q) : p x := by
  rw [h hq]; assumption
```

在这里，`h hq` 建立了等式 `x = y`。

多个重写可以用 `rw`` [t_1, ..., t_n]` 符号组合起来， 这只是 `rw``[t_1]; ...;``rw`` [t_n]` 的简写。前面的例子可以写成如下形式：

```lean
variable (k : Nat) (f : Nat → Nat)

example (h₁ : f 0 = 0) (h₂ : k = 0) : f k = 0 := by
  rw [h₂, h₁]
```

默认情况下，`rw` 使用正向的等式，将左手边与一个表达式匹配，并将其替换为右手边。 `←t` 符号可以用来指示策略在反方向使用等式 `t`。

```lean
variable (a b : Nat) (f : Nat → Nat)

example (h₁ : a = b) (h₂ : f a = 0) : f b = 0 := by
  rw [←h₁, h₂]
```

在这个例子中，项 `←h₁` 指示重写器将 `b` 替换为 `a`。 在编辑器中，你可以把向后的箭头输入为 `\l`。你也可以使用 ASCII 等效符号 `<-`。

有时，恒等式的左手边可以匹配模式中的多个子项，在这种情况下，`rw` 策略会选择它在遍历该项时发现的第一个匹配。 如果那不是你想要的，你可以使用额外的参数来指定合适的子项。

```lean
example (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_comm b, ← Nat.add_assoc]

example (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm b]

example (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm _ b]
```

在上面的第一个例子中，第一步将 `a + b + c` 重写为 `a`` + (``b + c``)`。 下一步对 `b + c` 项应用交换律；如果不指定参数，该策略将把 `a`` + (``b + c``)` 重写为 `(``b + c``) + ``a`。 最后，最后一步在反方向应用结合律，将 `a`` + (``c`` + ``b``)` 重写为 `a + c + b`。 接下来的两个例子则是应用结合律，将两边的括号移到右边，然后交换 `b` 和 `c`。 注意，最后一个例子通过指定 `Nat.add_comm` 的第二个参数，指定了重写应该发生在右手边。

注意，最后一个例子通过指定 `Nat.add_comm` 的第二个参数，指定了重写应该发生在右手边。

默认情况下，`rw` 策略只影响目标。`rw``[t]``at`` h` 符号将重写应用于假设 `h`。

```lean
example (f : Nat → Nat) (a : Nat) (h : a + 0 = 0) : f a = f 0 := by
  rw [Nat.add_zero] at h
  rw [h]
```

第一步，`rw [Nat.add_zero] at h`，将假设 `a + 0 = 0` 重写为 `a = 0`。 然后新的假设 `a = 0` 被用来将目标重写为 `f 0``=``f 0`。

`rw` 策略并不局限于命题。在下面的例子中，我们使用 `rw``[h]``at`` t` 来将假设 `t : Tuple α n` 重写为 `t : Tuple α`` 0`。

```lean
def Tuple (α : Type) (n : Nat) :=
  { as : List α // as.length = n }

example (n : Nat) (h : n = 0) (t : Tuple α n) : Tuple α 0 := by
  rw [h] at t
  exact t
```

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

## 分解策略 (Split Tactic) {#split-tactic}

```lean
def f (x y z : Nat) : Nat :=
  match x, y, z with
  | 5, _, _ => y
  | _, 5, _ => y
  | _, _, 5 => y
  | _, _, _ => 1

example (x y z : Nat) : x ≠ 5 → y ≠ 5 → z ≠ 5 → z = w → f x y w = 1 := by
  intros
  simp [f]
  split
  . contradiction
  . contradiction
  . contradiction
  . rfl
```

我们可以将上面的策略证明压缩如下。

```lean
def f (x y z : Nat) : Nat :=
 match x, y, z with
 | 5, _, _ => y
 | _, 5, _ => y
 | _, _, 5 => y
 | _, _, _ => 1
------
example (x y z : Nat) :
  x ≠ 5 → y ≠ 5 → z ≠ 5 → z = w →
  f x y w = 1 := by
  intros; simp [f]; split <;> first | contradiction | rfl
```

策略 `split <;> first | contradiction | rfl` 首先应用 `split` 策略， 然后对于生成的每个目标，它尝试执行 `contradiction`，如果 `contradiction` 失败，则尝试执行 `rfl`。 与 `simp` 类似，我们可以将 `split` 应用于特定的假设：

```lean
def g (xs ys : List Nat) : Nat :=
  match xs, ys with
  | [a, b], _ => a+b+1
  | _, [b, _] => b+1
  | _, _      => 1

example (xs ys : List Nat) (h : g xs ys = 0) : False := by
  simp [g] at h; split at h <;> simp +arith at h
```

## 可扩展策略 (Extensible Tactics) {#extensible-tactics}

```lean
-- Define a new tactic notation
syntax "triv" : tactic

macro_rules
  | `(tactic| triv) => `(tactic| assumption)

example (h : p) : p := by
  triv

-- You cannot prove the following theorem using `triv`
-- example (x : α) : x = x := by
--  triv

-- Let's extend `triv`. The tactic interpreter
-- tries all possible macro extensions for `triv` until one succeeds
macro_rules
  | `(tactic| triv) => `(tactic| rfl)

example (x : α) : x = x := by
  triv

example (x : α) (h : p) : x = x ∧ p := by
  apply And.intro <;> triv

-- We now add a (recursive) extension
macro_rules | `(tactic| triv) => `(tactic| apply And.intro <;> triv)

example (x : α) (h : p) : x = x ∧ p := by
  triv
```

## 练习 {#tactics-exercises}

1. 回到 命题和证明 和 全称量词和等式 中的练习， 现在尽可能多地使用策略证明来重做它们，并根据需要使用 `rw` 和 `simp`。

2. 使用策略组合器获得以下内容的一行证明：

```lean
example (p q r : Prop) (hp : p)
        : (p ∨ q ∨ r) ∧ (q ∨ p ∨ r) ∧ (q ∨ r ∨ p) := by
  sorry
```
