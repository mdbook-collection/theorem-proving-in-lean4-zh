## 商 {#quotients}

设 `α` 为任意类型，且 `r` 为 `α` 上的等价关系。在数学中， 常见的做法是形成 **商（Quotient）** `α / r`，即 `α` 中元素的类型 *模（modulo）* `r`。 从集合论的角度，可以将 `α / r` 视为 `α` 模 `r` 的等价类的集合。 若 `f : α → β` 是任意满足等价关系的函数，即对于任意 `x y : α`，`r x y` 蕴含 `f x = f y`，则 `f` *提升（lift）* 到函数 `f' : α / r → β`， 其在每个等价类 `⟦x⟧` 上由 `f' ⟦x⟧ = f x` 定义。 Lean 的标准库通过执行这些构造的附加常量来扩展构造演算，并将该最后的方程作为定义归约规则。

在最基本的表述形式中，商构造甚至不需要 `r` 成为一个等价关系。 下列常量被内置在 Lean 中：

```lean
namespace Hidden
------
universe u v

axiom Quot : {α : Sort u} → (α → α → Prop) → Sort u

axiom Quot.mk : {α : Sort u} → (r : α → α → Prop) → α → Quot r

axiom Quot.ind :
    ∀ {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop},
      (∀ a, β (Quot.mk r a)) → (q : Quot r) → β q

axiom Quot.lift :
    {α : Sort u} → {r : α → α → Prop} → {β : Sort u} → (f : α → β)
    → (∀ a b, r a b → f a = f b) → Quot r → β
------
end Hidden
```

第一条公理根据任何二元关系 `r` 的类型 `α` 形成类型 `Quot r`。 第二条公理将 `α` 映射到 `Quot α`，因此若 `r : α → α → Prop` 且 `a : α`， 则 `Quot.mk r a` 是 `Quot r` 的一个元素。 第三条公理 `Quot.ind` 是说 `Quot.mk r a` 的每个元素都属于此形式。 至于 `Quot.lift`，给定函数 `f : α → β`，若 `h` 是一个“`f` 遵循关系 `r`”的证明，则 `Quot.lift f h` 是 `Quot r` 上的对应函数。 其思想是对于 `α` 中的每个元素 `a`，函数 `Quot.lift f h` 将 `Quot.mk r a`（包含 `a` 的 `r`-类）映射到 `f a`， 其中 `h` 表明此函数是良定义的。事实上，计算公理被声明为一个归约规则， 如下方的证明所示。

```lean
def mod7Rel (x y : Nat) : Prop :=
  x % 7 = y % 7

-- the quotient type
#check (Quot mod7Rel : Type)

-- the class of numbers equivalent to 4
#check (Quot.mk mod7Rel 4 : Quot mod7Rel)

def f (x : Nat) : Bool :=
  x % 7 = 0

theorem f_respects (a b : Nat) (h : mod7Rel a b) : f a = f b := by
  simp [mod7Rel, f] at *
  rw [h]

#check (Quot.lift f f_respects : Quot mod7Rel → Bool)

-- the computation principle
example (a : Nat) : Quot.lift f f_respects (Quot.mk mod7Rel a) = f a :=
  rfl
```

四个常量 `Quot`、`Quot.mk`、`Quot.ind` 和 `Quot.lift` 在它们本身上并不强。 你可以检查如果我们把 `Quot r` 简单地取为 `α`，并取 `Quot.lift` 为恒等函数 （忽略 `h`），那么 `Quot.ind` 将得到满足。 由于这个原因，这四个常量并没有被看作附加公理。

```lean
namespace Hidden
universe u v
------
axiom Quot.sound :
      ∀ {α : Type u} {r : α → α → Prop} {a b : α},
        r a b → Quot.mk r a = Quot.mk r b
```

这条公理断言 `α` 的任何两个元素，只要满足关系 `r`，就能在商中被识别。 如果定理或定义使用了 `Quot.sound`，它将会在 `#print axioms` 命令中显示。

当然，当 `r` 是等价关系时，商集的结构是最常用的。给定上面的 `r`， 如果我们根据法则 `r' a b` 当且仅当 `Quot.mk r a = Quot.mk r b` 定义 `r'`， 那么显然 `r'` 就是一个等价关系。事实上，`r'` 是函数 `fun a => Quot.mk r a` 的 *核（Kernel）* 。公理 `Quot.sound` 表明 `r a b` 蕴含 `r' a b`。 使用 `Quot.lift` 和 `Quot.ind`，我们可以证明 `r'` 是包含 `r` 的最小的等价关系， 意思就是，如果 `r''` 是包含 `r` 的任意等价关系，则 `r' a b` 蕴含 `r'' a b`。 特别地，如果 `r` 开始就是一个等价关系，那么对任意 `a` 和 `b`，我们都有 `r a b` 当且仅当 `r' a b`。

为支持这种通用使用案例，标准库定义了 *广集（Setoid）* 的概念， 它只是一个带有与之关联的等价关系的类型：

```lean
namespace Hidden
------
class Setoid (α : Sort u) where
  r : α → α → Prop
  iseqv : Equivalence r

instance {α : Sort u} [Setoid α] : HasEquiv α :=
  ⟨Setoid.r⟩

namespace Setoid

variable {α : Sort u} [Setoid α]

theorem refl (a : α) : a ≈ a :=
  iseqv.refl a

theorem symm {a b : α} (hab : a ≈ b) : b ≈ a :=
  iseqv.symm hab

theorem trans {a b c : α} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c :=
  iseqv.trans hab hbc

end Setoid
------
end Hidden
```

给定一个类型 `α`，其上的关系 `r`， 以及一个证明 `iseqv` 证明 `r` 是一个等价关系， 我们可以定义 `Setoid` 类的一个实例。

```lean
namespace Hidden
------
def Quotient {α : Sort u} (s : Setoid α) :=
  @Quot α Setoid.r
------
end Hidden
```

常量 `Quotient.mk`、`Quotient.ind`、`Quotient.lift` 以及 `Quotient.sound` 仅为 `Quot` 对应元素的特化形式。 类型类推断能找到与类型 `α` 关联的广集，这带来了大量好处。 首先，我们可以对 `Setoid.r a b` 使用符号 `a ≈ b`（用 `\approx` 输入）， 其中 `Setoid` 的实例在符号 `Setoid.r` 中是内隐的。 我们可以使用通用定理 `Setoid.refl`、`Setoid.symm`、`Setoid.trans` 来推断关系。具体来说，在商中，我们可以使用定理 `Quotient.exact`：

```lean
Quotient.exact {α : Sort u} {s : Setoid α} {a b : α} :
  Quotient.mk s a = Quotient.mk s b →
  a ≈ b
```

结合 `Quotient.sound`，这意味着商的各个元素精确对应于 `α` 中各元素的等价类。

回顾一下标准库中的 `α × β` 代表类型 `α` 和 `β` 的笛卡尔积。 为了说明商的用法，让我们将类型为 `α` 的元素构成的 *无序对（Unordered Pair）* 的类型定义为 `α × α` 类型的商。首先，我们定义相关的等价关系：

```lean
private def eqv (p₁ p₂ : α × α) : Prop :=
  (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) ∨ (p₁.1 = p₂.2 ∧ p₁.2 = p₂.1)

infix:50 " ~ " => eqv
```

下一步是证明 `eqv` 实际上是一个等价关系，即满足自反性、对称性和传递性。 我们可以使用依值模式匹配进行情况分析，将假设分解然后重新组合以得出结论， 从而以一种简便易读的方式证明这三个事实。

```lean
private def eqv (p₁ p₂ : α × α) : Prop :=
  (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) ∨ (p₁.1 = p₂.2 ∧ p₁.2 = p₂.1)
infix:50 " ~ " => eqv
------
private theorem eqv.refl (p : α × α) : p ~ p :=
  Or.inl ⟨rfl, rfl⟩

private theorem eqv.symm : ∀ {p₁ p₂ : α × α}, p₁ ~ p₂ → p₂ ~ p₁
  | (a₁, a₂), (b₁, b₂), (Or.inl ⟨a₁b₁, a₂b₂⟩) =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (Or.inr ⟨a₁b₂, a₂b₁⟩) =>
    Or.inr (by simp_all)

private theorem eqv.trans : ∀ {p₁ p₂ p₃ : α × α}, p₁ ~ p₂ → p₂ ~ p₃ → p₁ ~ p₃
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inl (by simp_all)

private theorem is_equivalence : Equivalence (@eqv α) :=
  { refl := eqv.refl, symm := eqv.symm, trans := eqv.trans }
```

现在我们已经证明了 `eqv` 是一个等价关系，我们可以构造一个 `Setoid (α × α)`， 并使用它来定义无序对的类型 `UProd α`。

```lean
private def eqv (p₁ p₂ : α × α) : Prop :=
  (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) ∨ (p₁.1 = p₂.2 ∧ p₁.2 = p₂.1)
infix:50 " ~ " => eqv
private theorem eqv.refl (p : α × α) : p ~ p :=
  Or.inl ⟨rfl, rfl⟩
private theorem eqv.symm : ∀ {p₁ p₂ : α × α}, p₁ ~ p₂ → p₂ ~ p₁
  | (a₁, a₂), (b₁, b₂), (Or.inl ⟨a₁b₁, a₂b₂⟩) =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (Or.inr ⟨a₁b₂, a₂b₁⟩) =>
    Or.inr (by simp_all)
private theorem eqv.trans : ∀ {p₁ p₂ p₃ : α × α}, p₁ ~ p₂ → p₂ ~ p₃ → p₁ ~ p₃
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inl (by simp_all)
private theorem is_equivalence : Equivalence (@eqv α) :=
  { refl := eqv.refl, symm := eqv.symm, trans := eqv.trans }
------
instance uprodSetoid (α : Type u) : Setoid (α × α) where
  r     := eqv
  iseqv := is_equivalence

def UProd (α : Type u) : Type u :=
  Quotient (uprodSetoid α)

namespace UProd

def mk {α : Type} (a₁ a₂ : α) : UProd α :=
  Quotient.mk' (a₁, a₂)

notation "{ " a₁ ", " a₂ " }" => mk a₁ a₂

end UProd
```

注意，我们局部地将无序对的符号 `{a₁, a₂}` 定义为 `Quotient.mk' (a₁, a₂)`。 这对于演示目的很有用，但通常不是一个好主意，因为该符号会遮蔽花括号的其他用途， 例如用于记录和集合。

我们可以使用 `Quot.sound` 轻松证明 `{a₁, a₂} = {a₂, a₁}`， 因为我们有 `(a₁, a₂) ~ (a₂, a₁)`。

```lean
private def eqv (p₁ p₂ : α × α) : Prop :=
  (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) ∨ (p₁.1 = p₂.2 ∧ p₁.2 = p₂.1)
infix:50 " ~ " => eqv
private theorem eqv.refl (p : α × α) : p ~ p :=
  Or.inl ⟨rfl, rfl⟩
private theorem eqv.symm : ∀ {p₁ p₂ : α × α}, p₁ ~ p₂ → p₂ ~ p₁
  | (a₁, a₂), (b₁, b₂), (Or.inl ⟨a₁b₁, a₂b₂⟩) =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (Or.inr ⟨a₁b₂, a₂b₁⟩) =>
    Or.inr (by simp_all)
private theorem eqv.trans : ∀ {p₁ p₂ p₃ : α × α}, p₁ ~ p₂ → p₂ ~ p₃ → p₁ ~ p₃
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inl (by simp_all)
private theorem is_equivalence : Equivalence (@eqv α) :=
  { refl := eqv.refl, symm := eqv.symm, trans := eqv.trans }
instance uprodSetoid (α : Type u) : Setoid (α × α) where
  r     := eqv
  iseqv := is_equivalence
def UProd (α : Type u) : Type u :=
  Quotient (uprodSetoid α)
namespace UProd
def mk {α : Type} (a₁ a₂ : α) : UProd α :=
  Quotient.mk' (a₁, a₂)
notation "{ " a₁ ", " a₂ " }" => mk a₁ a₂
------
theorem mk_eq_mk (a₁ a₂ : α) : {a₁, a₂} = {a₂, a₁} :=
  Quot.sound (Or.inr ⟨rfl, rfl⟩)
------
end UProd
```

为了完成这个例子，给定 `a : α` 和 `u : UProd α`， 我们定义命题 `a`` ∈ ``u`，如果 `a` 是无序对 `u` 的元素之一，则该命题成立。首先，我们在（有序）对上定义一个类似的命题 `mem_fn`` a`` u`；然后我们用引理 `mem_respects` 证明 `mem_fn` 遵循等价关系 `eqv`。 这是 Lean 标准库中广泛使用的一种惯用语。

```lean
set_option linter.unusedVariables false
private def eqv (p₁ p₂ : α × α) : Prop :=
  (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) ∨ (p₁.1 = p₂.2 ∧ p₁.2 = p₂.1)
infix:50 " ~ " => eqv
private theorem eqv.refl (p : α × α) : p ~ p :=
  Or.inl ⟨rfl, rfl⟩
private theorem eqv.symm : ∀ {p₁ p₂ : α × α}, p₁ ~ p₂ → p₂ ~ p₁
  | (a₁, a₂), (b₁, b₂), (Or.inl ⟨a₁b₁, a₂b₂⟩) =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (Or.inr ⟨a₁b₂, a₂b₁⟩) =>
    Or.inr (by simp_all)
private theorem eqv.trans : ∀ {p₁ p₂ p₃ : α × α}, p₁ ~ p₂ → p₂ ~ p₃ → p₁ ~ p₃
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inl (by simp_all)
private theorem is_equivalence : Equivalence (@eqv α) :=
  { refl := eqv.refl, symm := eqv.symm, trans := eqv.trans }
instance uprodSetoid (α : Type u) : Setoid (α × α) where
  r     := eqv
  iseqv := is_equivalence
def UProd (α : Type u) : Type u :=
  Quotient (uprodSetoid α)
namespace UProd
def mk {α : Type} (a₁ a₂ : α) : UProd α :=
  Quotient.mk' (a₁, a₂)
notation "{ " a₁ ", " a₂ " }" => mk a₁ a₂
theorem mk_eq_mk (a₁ a₂ : α) : {a₁, a₂} = {a₂, a₁} :=
  Quot.sound (Or.inr ⟨rfl, rfl⟩)
------
private def mem_fn (a : α) : α × α → Prop
  | (a₁, a₂) => a = a₁ ∨ a = a₂

-- auxiliary lemma for proving mem_respects
private theorem mem_swap {a : α} :
      ∀ {p : α × α}, mem_fn a p = mem_fn a (⟨p.2, p.1⟩)
  | (a₁, a₂) => by
    apply propext
    apply Iff.intro
    . intro
      | Or.inl h => exact Or.inr h
      | Or.inr h => exact Or.inl h
    . intro
      | Or.inl h => exact Or.inr h
      | Or.inr h => exact Or.inl h

private theorem mem_respects : {p₁ p₂ : α × α} → (a : α) → p₁ ~ p₂ → mem_fn a p₁ = mem_fn a p₂
  | (a₁, a₂), (b₁, b₂), a, Or.inl ⟨a₁b₁, a₂b₂⟩ => by
    simp_all
  | (a₁, a₂), (b₁, b₂), a, Or.inr ⟨a₁b₂, a₂b₁⟩ => by
    simp_all only
    apply mem_swap

def mem (a : α) (u : UProd α) : Prop :=
  Quot.liftOn u (fun p => mem_fn a p) (fun p₁ p₂ e => mem_respects a e)

infix:50 (priority := high) " ∈ " => mem

theorem mem_mk_left (a b : α) : a ∈ {a, b} :=
  Or.inl rfl

theorem mem_mk_right (a b : α) : b ∈ {a, b} :=
  Or.inr rfl

theorem mem_or_mem_of_mem_mk {a b c : α} : c ∈ {a, b} → c = a ∨ c = b :=
  fun h => h
---------
end UProd
```

为了方便起见，标准库还定义了用于提升二元函数的 `Quotient.lift₂`， 以及用于两个变量归纳的 `Quotient.ind₂`。

我们在本节的最后给出一些提示，说明为什么商构造蕴含函数外延性。 不难证明 `(x : α) → β x` 上的外延相等是一个等价关系， 因此我们可以考虑“在等价意义下”的函数类型 `extfun α β`。 当然，应用（Application）遵循该等价关系，即如果 `f₁` 等价于 `f₂`， 则 `f₁ a` 等于 `f₂ a`。因此，应用产生了一个函数 `extfun_app : extfun α β → (x : α) → β x`。但是对于每个 `f`， `extfun_app (.mk _ f)` 在定义上等于 `fun x => f x`， 而后者在定义上又等于 `f`。因此，当 `f₁` 和 `f₂` 外延相等时， 我们有以下等式链：

```lean
variable {α : Sort u} {β : α → Sort v}

def extfun (α : Sort u) (β : α → Sort v) := Quot (fun (f g : (x : α) → β x) => ∀ x, f x = g x)

def extfun_app {α β} (f : extfun α β) (x : α) : β x :=
  Quot.lift (· x) (by intros; simp [*]) f
----------
example (f₁ f₂ : (x : α) → β x) (h : ∀ x, f₁ x = f₂ x) :=
  calc f₁
    _ = extfun_app (.mk _ f₁) := rfl
    _ = extfun_app (.mk _ f₂) := by rw [Quot.sound]; trivial
    _ = f₂ := rfl
```

结果是，`f₁` 等于 `f₂`。
