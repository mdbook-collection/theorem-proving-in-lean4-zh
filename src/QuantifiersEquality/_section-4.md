## 存在量词 {#the-existential-quantifier}

最后，考虑存在量词，它可以写成 `exists x : α, p x` 或 `∃ x : α, p x`。这两个版本实际上都是 Lean 库中定义的更冗长的表达式 `Exists (fun x : α => p x)` 的记法上的便利缩写。

正如你现在所期望的，库中既包含引入规则也包含消去规则。引入规则很简单：要证明 `∃ x : α, p x`，只需提供一个合适的项 `t` 和 `p t` 的证明。这里有一些例子：

```lean
example : ∃ x : Nat, x > 0 :=
  have h : 1 > 0 := Nat.zero_lt_succ 0
  Exists.intro 1 h

example (x : Nat) (h : x > 0) : ∃ y, y < x :=
  Exists.intro 0 h

example (x y z : Nat) (hxy : x < y) (hyz : y < z) : ∃ w, x < w ∧ w < z :=
  Exists.intro y (And.intro hxy hyz)

#check @Exists.intro -- @Exists.intro : ∀ {α : Sort u_1} {p : α → Prop} (w : α), p w → Exists p
```

当类型从上下文中很清楚时，我们可以为 `Exists.intro t h` 使用匿名构造器记法 `⟨t, h⟩`。

```lean
example : ∃ x : Nat, x > 0 :=
  have h : 1 > 0 := Nat.zero_lt_succ 0
  ⟨1, h⟩

example (x : Nat) (h : x > 0) : ∃ y, y < x :=
  ⟨0, h⟩

example (x y z : Nat) (hxy : x < y) (hyz : y < z) : ∃ w, x < w ∧ w < z :=
  ⟨y, hxy, hyz⟩
```

注意，`Exists.intro` 具有隐式参数：Lean 必须在结论 `∃ x, p x` 中推断谓词 `p : α → Prop`。这并非易事。例如，如果我们有 `hg : g 0 0 = 0` 并编写 `Exists.intro 0 hg`，则谓词 `p` 有许多可能的值，对应于定理 `∃ x, g x x = x`、`∃ x, g x x = 0`、`∃ x, g x 0 = x` 等。Lean 使用上下文来推断哪一个是合适的。下面的示例说明了这一点，其中我们将选项 `pp.explicit` 设置为 true，以要求 Lean 的漂亮打印机显示隐式参数。

```lean
variable (g : Nat → Nat → Nat)

theorem gex1 (hg : g 0 0 = 0) : ∃ x, g x x = x := ⟨0, hg⟩
theorem gex2 (hg : g 0 0 = 0) : ∃ x, g x 0 = x := ⟨0, hg⟩
theorem gex3 (hg : g 0 0 = 0) : ∃ x, g 0 0 = x := ⟨0, hg⟩
theorem gex4 (hg : g 0 0 = 0) : ∃ x, g x x = 0 := ⟨0, hg⟩

set_option pp.explicit true  -- display implicit arguments

#print gex1

#print gex2

#print gex3

#print gex4
```

我们可以将 `Exists.intro` 视为一种信息隐藏操作，因为它隐藏了断言主体的见证。存在消去规则 `Exists.elim` 执行相反的操作。它允许我们通过证明 `q` 从任意值 `w` 的 `p w` 推导出来，从而从 `∃ x : α, p x` 证明命题 `q`。粗略地说，既然我们知道存在一个满足 `p x` 的 `x`，我们可以给它起个名字，比如 `w`。如果 `q` 不涉及 `w`，那么证明 `q` 从 `p w` 推导出来就等同于证明 `q` 从任何此类 `x` 的存在性推导出来。这里有一个例子：

```lean
variable (α : Type) (p q : α → Prop)

example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  Exists.elim h
    (fun w =>
     fun hw : p w ∧ q w =>
     show ∃ x, q x ∧ p x from ⟨w, hw.right, hw.left⟩)
```

将存在消去规则与析取消去规则进行比较可能会有所帮助：断言 `∃ x : α, p x` 可以被视为命题 `p a` 的巨大析取，其中 `a` 遍历 `α` 的所有元素。请注意，匿名构造器记法 `⟨w, hw.right, hw.left⟩` 缩写了嵌套的构造器应用；我们同样可以写成 `⟨``w``, ⟨``hw.right``, ``hw.left``⟩⟩`。

注意，存在命题与依值类型一节中描述的 Sigma 类型非常相似。区别在于存在命题是 **命题（propositions）**，而 Sigma 类型是 **类型（types）**。除此之外，它们非常相似。给定谓词 `p : α → Prop` 和类型族 `β : α → Type`，对于具有 `h : p a` 和 `h' : β a` 的项 `a : α`，项 `Exists.intro a h` 的类型为 `(∃ x : α, p x) : Prop`，而 `Sigma.mk a h'` 的类型为 `(Σ x : α, β x)`。`∃` 和 `Σ` 之间的相似性是 *Curry-Howard 同构* 的另一个例子。

Lean 提供了一种更方便的方法，可以使用 `match` 表达式从存在量词中消去：

```lean
variable (α : Type) (p q : α → Prop)

example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  match h with
  | ⟨w, hw⟩ => ⟨w, hw.right, hw.left⟩
```

`match` 表达式是 Lean 函数定义系统的一部分，它提供了方便且富有表现力的方式来定义复杂函数。再一次，正是 *Curry-Howard 同构* 允许我们也将这种机制用于编写证明。`match` 语句将存在断言「解构」为组件 `w` 和 `hw`，然后可以在语句主体中使用它们来证明命题。为了更清晰起见，我们可以对 match 中使用的类型进行注释：

```lean
variable (α : Type) (p q : α → Prop)
------
example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  match h with
  | ⟨(w : α), (hw : p w ∧ q w)⟩ => ⟨w, hw.right, hw.left⟩
```

我们甚至可以使用 match 语句同时分解合取式：

```lean
variable (α : Type) (p q : α → Prop)
------
example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  match h with
  | ⟨w, hpw, hqw⟩ => ⟨w, hqw, hpw⟩
```

Lean 还提供了一个模式匹配 `let` 表达式：

```lean
variable (α : Type) (p q : α → Prop)
------
example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  let ⟨w, hpw, hqw⟩ := h
  ⟨w, hqw, hpw⟩
```

这本质上只是上述 `match` 结构的替代记法。Lean 甚至允许我们在 `fun` 表达式中使用隐式 `match`：

```lean
variable (α : Type) (p q : α → Prop)
------
example : (∃ x, p x ∧ q x) → ∃ x, q x ∧ p x :=
  fun ⟨w, hpw, hqw⟩ => ⟨w, hqw, hpw⟩
```

我们将在 归纳与递归 中看到，所有这些变体都是更通用的模式匹配结构的实例。

```lean
def IsEven (a : Nat) := ∃ b, a = 2 * b

theorem even_plus_even (h1 : IsEven a) (h2 : IsEven b) :
    IsEven (a + b) :=
  Exists.elim h1 (fun w1 (hw1 : a = 2 * w1) =>
  Exists.elim h2 (fun w2 (hw2 : b = 2 * w2) =>
    Exists.intro (w1 + w2)
      (calc a + b
        _ = 2 * w1 + 2 * w2 := by rw [hw1, hw2]
        _ = 2 * (w1 + w2)   := by rw [Nat.mul_add])))
```

在下面的例子中，我们将 `IsEven a` 定义为 `∃ b, a = 2 * b`，然后证明两个偶数之和是一个偶数。

使用本章中描述的各种工具：match 语句、匿名构造器和 `rewrite` 策略，我们可以简洁地编写此证明如下：

```lean
def IsEven (a : Nat) := ∃ b, a = 2 * b
------
theorem even_plus_even (h1 : IsEven a) (h2 : IsEven b) :
    IsEven (a + b) :=
  match h1, h2 with
  | ⟨w1, hw1⟩, ⟨w2, hw2⟩ =>
    ⟨w1 + w2, by rw [hw1, hw2, Nat.mul_add]⟩
```

正如构造性的「或」比经典逻辑的「或」更强一样，构造性的「存在」也比经典逻辑的「存在」更强。例如，下面的蕴涵式需要经典推理，因为从构造性的观点来看，知道并非每个 `x` 都满足 `¬ p` 并不等同于拥有一个满足 `p` 的特定 `x`。

```lean
open Classical
variable (p : α → Prop)

example (h : ¬ ∀ x, ¬ p x) : ∃ x, p x :=
  byContradiction
    (fun h1 : ¬ ∃ x, p x =>
      have h2 : ∀ x, ¬ p x :=
        fun x =>
        fun h3 : p x =>
        have h4 : ∃ x, p x := ⟨x, h3⟩
        show False from h1 h4
      show False from h h2)
```

接下来是一些涉及存在量词的常见恒等式。在下面的练习中，我们鼓励你尽可能多地证明它们。我们还留给你去确定哪些是非构造性的，因此需要某种形式的经典推理。

```lean
open Classical

variable (α : Type) (p q : α → Prop)
variable (r : Prop)

example : (∃ x : α, r) → r := sorry
example (a : α) : r → (∃ x : α, r) := sorry
example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r := sorry
example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) := sorry

example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) := sorry
example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) := sorry
example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) := sorry
example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) := sorry

example : (∀ x, p x → r) ↔ (∃ x, p x) → r := sorry
example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r := sorry
example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) := sorry
```

注意，第二个例子和最后两个例子需要假设类型 `α` 至少有一个元素 `a`。

这里是其中两个较难问题的解答：

```lean
open Classical

variable (α : Type) (p q : α → Prop)
variable (a : α)
variable (r : Prop)

example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) :=
  Iff.intro
    (fun ⟨a, (h1 : p a ∨ q a)⟩ =>
      Or.elim h1
        (fun hpa : p a => Or.inl ⟨a, hpa⟩)
        (fun hqa : q a => Or.inr ⟨a, hqa⟩))
    (fun h : (∃ x, p x) ∨ (∃ x, q x) =>
      Or.elim h
        (fun ⟨a, hpa⟩ => ⟨a, (Or.inl hpa)⟩)
        (fun ⟨a, hqa⟩ => ⟨a, (Or.inr hqa)⟩))

example : (∃ x, p x → r) ↔ (∀ x, p x) → r :=
  Iff.intro
    (fun ⟨b, (hb : p b → r)⟩ =>
     fun h2 : ∀ x, p x =>
     show r from hb (h2 b))
    (fun h1 : (∀ x, p x) → r =>
     show ∃ x, p x → r from
       byCases
         (fun hap : ∀ x, p x => ⟨a, λ h' => h1 hap⟩)
         (fun hnap : ¬ ∀ x, p x =>
          byContradiction
            (fun hnex : ¬ ∃ x, p x → r =>
              have hap : ∀ x, p x :=
                fun x =>
                byContradiction
                  (fun hnp : ¬ p x =>
                    have hex : ∃ x, p x → r := ⟨x, (fun hp => absurd hp hnp)⟩
                    show False from hnex hex)
              show False from hnap hap)))
```
