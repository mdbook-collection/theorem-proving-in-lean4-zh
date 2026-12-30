## 相等 {#equality}

现在让我们转向 Lean 库中定义的最基本的关系之一，即相等关系。在关于 归纳类型 的章节中，我们将解释如何从 Lean 逻辑框架的原语中定义相等。与此同时，在这里我们解释如何使用它。

当然，相等的一个基本性质是它是一个等价关系：

```lean
#check Eq.refl    -- Eq.refl.{u_1} {α : Sort u_1} (a : α) : a = a

#check Eq.symm    -- Eq.symm.{u} {α : Sort u} {a b : α} (h : a = b) : b = a

#check Eq.trans   -- Eq.trans.{u} {α : Sort u} {a b c : α} (h₁ : a = b) (h₂ : b = c) : a = c
```

我们可以通过告诉 Lean 不要插入隐式参数（在这里显示为元变量）来使输出更容易阅读。

```lean
universe u

#check @Eq.refl.{u}   -- @Eq.refl : ∀ {α : Sort u} (a : α), a = a

#check @Eq.symm.{u}   -- @Eq.symm : ∀ {α : Sort u} {a b : α}, a = b → b = a

#check @Eq.trans.{u}  -- @Eq.trans : ∀ {α : Sort u} {a b c : α}, a = b → b = c → a = c
```

标记 `.{u}` 告诉 Lean 在宇宙 `u` 实例化常量。

因此，例如，我们可以将上一节中的示例专门用于相等关系：

```lean
variable (α : Type) (a b c d : α)
variable (hab : a = b) (hcb : c = b) (hcd : c = d)

example : a = d :=
  Eq.trans (Eq.trans hab (Eq.symm hcb)) hcd
```

我们也可以使用投影记法：

```lean
variable (α : Type) (a b c d : α)
variable (hab : a = b) (hcb : c = b) (hcd : c = d)
------
example : a = d := (hab.trans hcb.symm).trans hcd
```

自反性比看起来更强大。回想一下，构造演算中的项具有计算解释，并且逻辑框架将具有共同归约结果的项视为相同。因此，一些非平凡的恒等式可以通过自反性来证明：

```lean
variable (α β : Type)

example (f : α → β) (a : α) : (fun x => f x) a = f a := Eq.refl _
example (a : α) (b : β) : (a, b).1 = a := Eq.refl _
example : 2 + 3 = 5 := Eq.refl _
```

框架的这一特性非常重要，以至于库为 `Eq.refl _` 定义了一个记法 `rfl`：

```lean
variable (α β : Type)
------
example (f : α → β) (a : α) : (fun x => f x) a = f a := rfl
example (a : α) (b : β) : (a, b).1 = a := rfl
example : 2 + 3 = 5 := rfl
```

然而，相等不仅仅是一个等价关系。它具有一个重要的性质，即每个断言都遵循这种等价性，也就是说，我们可以替换相等的表达式而不改变真值。也就是说，给定 `h1 : a = b` 和 `h2 : p a`，我们可以使用替换构造 `p b` 的证明：`Eq.subst h1 h2`。

```lean
example (α : Type) (a b : α) (p : α → Prop)
        (h1 : a = b) (h2 : p a) : p b :=
  Eq.subst h1 h2

example (α : Type) (a b : α) (p : α → Prop)
    (h1 : a = b) (h2 : p a) : p b :=
  h1 ▸ h2
```

第二个演示中的三角形是建立在 `Eq.subst` 和 `Eq.symm` 之上的宏，你可以通过输入 `\t` 来输入它。

规则 `Eq.subst` 用于定义以下辅助规则，这些规则执行更显式的替换。它们旨在处理应用项，即形式为 `s t` 的项。具体来说，`congrArg` 可用于替换参数，`congrFun` 可用于替换正在应用的项，而 `congr` 可用于同时替换两者。

```lean
variable (α : Type)
variable (a b : α)
variable (f g : α → Nat)
variable (h₁ : a = b)
variable (h₂ : f = g)

example : f a = f b := congrArg f h₁
example : f a = g a := congrFun h₂ a
example : f a = g b := congr h₂ h₁
```

Lean 库包含大量的常用恒等式，例如：

```lean
variable (a b c : Nat)

example : a + 0 = a := Nat.add_zero a
example : 0 + a = a := Nat.zero_add a
example : a * 1 = a := Nat.mul_one a
example : 1 * a = a := Nat.one_mul a
example : a + b = b + a := Nat.add_comm a b
example : a + b + c = a + (b + c) := Nat.add_assoc a b c
example : a * b = b * a := Nat.mul_comm a b
example : a * b * c = a * (b * c) := Nat.mul_assoc a b c
example : a * (b + c) = a * b + a * c := Nat.mul_add a b c
example : a * (b + c) = a * b + a * c := Nat.left_distrib a b c
example : (a + b) * c = a * c + b * c := Nat.add_mul a b c
example : (a + b) * c = a * c + b * c := Nat.right_distrib a b c
```

请注意，`Nat.mul_add` 和 `Nat.add_mul` 分别是 `Nat.left_distrib` 和 `Nat.right_distrib` 的替代名称。上述性质是针对自然数（类型 `Nat`）陈述的。

下面是一个自然数计算的例子，它使用了替换结合结合律和分配律。

```lean
example (x y : Nat) :
    (x + y) * (x + y) =
    x * x + y * x + x * y + y * y :=
  have h1 : (x + y) * (x + y) = (x + y) * x + (x + y) * y :=
    Nat.mul_add (x + y) x y
  have h2 : (x + y) * (x + y) = x * x + y * x + (x * y + y * y) :=
    (Nat.add_mul x y x) ▸ (Nat.add_mul x y y) ▸ h1
  h2.trans (Nat.add_assoc (x * x + y * x) (x * y) (y * y)).symm
```

注意，`Eq.subst` 的第二个隐式参数（提供进行替换的上下文）的类型为 `α → Prop`。因此，推断此谓词需要 **高阶合一（higher-order unification）** 的实例。在一般情况下，确定是否存在高阶合一器的问题是不可判定的，Lean 最多只能提供该问题的不完美且近似的解决方案。因此，`Eq.subst` 并不总是能达到你想要的效果。宏 `h ▸ e` 使用更有效的启发式方法来计算此隐式参数，并且通常在应用 `Eq.subst` 失败的情况下成功。

由于等式推理非常普遍且重要，Lean 提供了许多机制来更有效地执行它。下一节提供的语法允许你以更自然、更清晰的方式编写计算证明。但更重要的是，等式推理得到了项重写器、简化器和其他自动化工具的支持。项重写器和简化器将在下一节中简要介绍，然后在下一章中进行更详细的介绍。
