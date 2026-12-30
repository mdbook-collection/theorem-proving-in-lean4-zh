# 依值类型论 {#dependent-type-theory}

依值类型论（Dependent type theory）是一种强大而富有表达力的语言，允许你表达复杂的数学断言， 编写复杂的硬件和软件规范，并以自然和统一的方式对这两者进行推理。 Lean 是基于一个被称为 *构造演算（Calculus of Constructions）* 的依值类型论的版本， 它拥有一个可数的非累积性宇宙（non-cumulative universe）的层次结构以及归纳类型（Inductive type）。 在本章结束时，你将学会一大部分。

## 简单类型论 {#simple-type-theory}

“类型论”得名于其中每个表达式都有一个关联的 *类型*。 例如，在一个给定的语境中，`x + 0` 可能表示一个自然数，`f` 可能表示一个定义在自然数上的函数。 对于那些喜欢精确定义的人来说，Lean 中的自然数是任意精度的无符号整数。

这里的一些例子展示了如何声明对象以及检查其类型。

```lean
/- 定义一些常数 -/

def m : Nat := 1       -- m 是自然数
def n : Nat := 0
def b1 : Bool := true  -- b1 是布尔型
def b2 : Bool := false

/- 检查类型 -/

#check m            -- m : Nat
#check n
#check n + 0        -- n + 0 : Nat
#check m * (n + 0)  -- m * (n + 0) : Nat
#check b1           -- b1 : Bool
-- "&&" 是布尔与
#check b1 && b2     -- b1 && b2 : Bool
-- 布尔或
#check b1 || b2     -- b1 || b2 : Bool
-- 布尔 "真"
#check true         -- Bool.true : Bool
/- 求值（Evaluate） -/
#eval 5 * 4         -- 20
#eval m + 2         -- 3
#eval b1 && b2      -- false
```

位于 `/-` 和 `-/` 之间的文本组成了一个注释块，会被 Lean 忽略。 类似地，两条横线 `--` 表示该行的其余部分包含也会被忽略的注释。 注释块可以嵌套，这样就可以“注释掉”一整块代码，这和许多编程语言都是一样的。

`def` 关键字声明工作环境中的新常量符号。在上面的例子中，`def m : Nat := 1` 定义了一个 `Nat` 类型的新常量 `m`，其值为 `1`。 `#check` 命令要求 Lean 报告它们的类型；在 Lean 中，用于向系统询问信息的辅助命令通常都以井号 (#) 开头。 `#eval` 命令让 Lean 计算给出的表达式。 你应该试试自己声明一些常量和检查一些表达式的类型。以这种方式声明新对象是试验系统的好方法。

简单类型论的强大之处在于，你可以从其他类型中构建新的类型。例如，如果 `a` 和 `b` 是类型，`a -> b` 表示从 `a` 到 `b` 的函数类型，`a × b` 表示由 `a` 元素与 `b` 元素配对构成的类型，也称为 *笛卡尔积*。注意 `×` 是一个 Unicode 符号。合理使用 Unicode 提高了易读性，所有现代编辑器都支持它。在 Lean 标准库中，你经常看到希腊字母表示类型，Unicode 符号 `→` 是 `->` 的更紧凑版本。

```lean
#check Nat → Nat      -- 用“\to” or "\r"来打出这个箭头
#check Nat -> Nat     -- 也可以用 ASCII 符号

#check Nat × Nat      -- 用"\times"打出乘号
#check Prod Nat Nat   -- 换成 ASCII 符号

#check Nat → Nat → Nat
#check Nat → (Nat → Nat)  -- 结果和上一个一样

#check Nat × Nat → Nat
#check (Nat → Nat) → Nat -- 一个“泛函”
```

```lean
#check Nat.succ     -- Nat.succ (n : Nat) : Nat
#check (0, 1)       -- (0, 1) : Nat × Nat
#check Nat.add      -- Nat.add : Nat → Nat → Nat

#check Nat.succ 2   -- Nat.succ 2 : Nat
#check Nat.add 3    -- Nat.add 3 : Nat → Nat
#check Nat.add 5 2  -- Nat.add 5 2 : Nat
#check (5, 9).1     -- (5, 9).fst : Nat
#check (5, 9).2     -- (5, 9).snd : Nat

#eval Nat.succ 2   -- 3
#eval Nat.add 5 2  -- 7
#eval (5, 9).1     -- 5
#eval (5, 9).2     -- 9
```

同样，你应该自己尝试一些例子。

让我们看一些基本语法。你可以通过输入 `\to` 或者 `\r` 或者 `\->` 来输入 Unicode 箭头 `→`。 你也可以使用 ASCII 替代符号 `->`，所以表达式 `Nat -> Nat` 和 `Nat → Nat` 意思是一样的。这两个表达式都表示以一个自然数作为输入并返回一个自然数作为输出的函数类型。 Unicode 符号 `×` 是笛卡尔积，用 `\times` 输入。通常使用小写的希腊字母 如 `α`，`β`，和 `γ` 来表示类型变量。你可以 用 `\a`，`\b`，和 `\g` 来输入它们。

这里还有一些需要注意的事情。第一，函数 `f` 应用到值 `x` 上写为 `f x`（例如，`Nat.succ 2`）。 第二，当写类型表达式时，箭头是 *右结合* 的；例如， `Nat.add` 的类型是 `Nat → Nat → Nat`，等价于 `Nat → (Nat → Nat)`。因此你可以 把 `Nat.add` 看作一个函数，它接受一个自然数并返回 另一个函数，该函数接受一个自然数并返回一个自然数。 在类型论中，这通常比把 `Nat.add` 写成接受一对自然数作为 输入并返回一个自然数作为输出的函数更方便。例如，它允许 你“部分应用”函数 `Nat.add`。上面的例子显示 `Nat.add 3` 具有类型 `Nat → Nat`，即 `Nat.add 3` 返回一个 “等待”第二个参数 `n` 的函数，然后 等价于写 `Nat.add 3 n`。

你已经看到，如果你有 `m : Nat` 和 `n : Nat`，那么 `(m, n)` 表示 `m` 和 `n` 的有序对，其类型为 `Nat × Nat`。这为你提供了一种创建自然数对的方法。 反过来，如果你有 `p : Nat × Nat`，那么你可以写 `p.1 : Nat` 和 `p.2 : Nat`。这为你提供了一种提取 其两个分量的方法。

## 类型作为对象 {#types-as-objects}

Lean 的依值类型论扩展简单类型论的一种方式是，类型本身（像 `Nat` 和 `Bool` 这样的实体）是一等公民，也就是说它们本身也是 对象。为了做到这一点，它们中的每一个也必须有一个 类型。

```lean
#check Nat
#check Bool
#check Nat → Bool
#check Nat × Bool
#check Nat → Nat
#check Nat × Nat → Nat
#check Nat → Nat → Nat
#check Nat → (Nat → Nat)
#check Nat → Nat → Bool
#check (Nat → Nat) → Nat
```

你可以看到上面的每个表达式都是类型为 `Type` 的对象。你也可以为类型声明新的常量：

```lean
def α : Type := Nat
def β : Type := Bool
def F : Type → Type := List
def G : Type → Type → Type := Prod

#check α        -- α : Type
#check F α      -- F α : Type
#check F Nat    -- F Nat : Type
#check G α      -- G α : Type → Type
#check G α β    -- G α β : Type
#check G α Nat  -- G α Nat : Type
```

正如上面的例子所示，你已经看到了一个类型为 `Type → Type → Type` 的函数示例，即笛卡尔积 `Prod`：

```lean
def α : Type := Nat
def β : Type := Bool

#check Prod α β       -- α × β : Type
#check α × β          -- α × β : Type

#check Prod Nat Nat   -- Nat × Nat : Type
#check Nat × Nat      -- Nat × Nat : Type
```

这里有另一个例子：给定任意类型 `α`，类型 `List α` 表示类型为 `α` 的元素的列表类型。

```lean
def α : Type := Nat

#check List α    -- List α : Type
#check List Nat  -- List Nat : Type
```

既然 Lean 中的每个表达式都有一个类型，那么很自然地会问： `Type` 本身有什么类型？

```lean
#check Type      -- Type : Type 1
```

你实际上已经遇到了 Lean 类型系统中最微妙的方面之一。 Lean 的底层基础有一个无限的类型层次结构：

```lean
#check Type     -- Type : Type 1
#check Type 1   -- Type 1 : Type 2
#check Type 2   -- Type 2 : Type 3
#check Type 3   -- Type 3 : Type 4
#check Type 4   -- Type 4 : Type 5
```

可以将 `Type 0` 想象成一个由“小”或“普通”类型组成的宇宙。 `Type 1` 则是一个更大的类型宇宙，它包含 `Type 0` 作为一个元素，而 `Type 2` 是一个更大的类型宇宙， 它包含 `Type 1` 作为一个元素。这个列表是无限的： 对于每个自然数 `n` 都有一个 `Type n`。`Type` 是 `Type 0` 的缩写：

```lean
#check Type
#check Type 0
```

下表可能有助于具体化所讨论的关系。 沿 x 轴的移动代表宇宙的变化，而沿 y 轴的移动 代表有时被称为“度”的变化。

- sort
- `Prop` (`Sort 0`)
- `Type` (`Sort 1`)
- `Type 1` (`Sort 2`)
- `Type 2` (`Sort 3`)
- ...
- type
- `True
  `
- `Bool
  `
- `Nat -> Type
  `
- `Type -> Type 1`
- ...
- term
- `True.intro
  `
- `true
  `
- `fun n => Fin n
  `
- `fun (_ : Type) => Type`
- ...

然而，有些操作需要在类型宇宙上具有 *多态性*。例如，`List α` 应该对任何类型 `α` 都有意义，无论 `α` 存在于哪个类型宇宙中。这解释了 函数 `List` 的类型签名：

```lean
#check List    -- List.{u} (α : Type u) : Type u
```

这里 `u` 是一个遍历类型级别的变量。 `#check` 命令的输出意味着只要 `α` 具有类型 `Type u`， `List α` 也具有类型 `Type u`。函数 `Prod` 具有 类似的多态性：

```lean
#check Prod    -- Prod.{u, v} (α : Type u) (β : Type v) : Type (max u v)
```

为了定义多态常量，Lean 允许你 使用 `universe` 命令显式声明宇宙变量：

```lean
universe u

def F (α : Type u) : Type u := Prod α α

#check F    -- F.{u} (α : Type u) : Type u
```

你可以通过在定义 `F` 时提供宇宙参数来避免使用 `universe` 命令：

```lean
def F.{u} (α : Type u) : Type u := Prod α α

#check F    -- F.{u} (α : Type u) : Type u
```

## 函数抽象和求值 {#function-abstraction-and-evaluation}

Lean 提供了一个 `fun`（或 `λ`）关键字，用于从表达式创建函数，如下所示：

```lean
#check fun (x : Nat) => x + 5   -- fun x => x + 5 : Nat → Nat
-- λ 和 fun 意思相同
#check λ (x : Nat) => x + 5     -- fun x => x + 5 : Nat → Nat
```

在这个例子中，类型 `Nat` 可以被推断出来：

```lean
#check fun x => x + 5   -- fun x => x + 5 : Nat → Nat
#check λ x => x + 5     -- fun x => x + 5 : Nat → Nat
```

你可以通过传递所需的参数来计算 lambda 函数：

```lean
#eval (λ x : Nat => x + 5) 10    -- 15
```

从另一个表达式创建函数的过程称为 *lambda 抽象*。假设你有变量 `x : α` 并且你可以 构造一个表达式 `t : β`，那么表达式 `fun (x : α) => t`， 或者等价地，`λ (x : α) => t`，是一个类型为 `α → β` 的对象。可以把 这看作是从 `α` 到 `β` 的函数，它将 任何值 `x` 映射到值 `t`。

这里还有一些例子

```lean
#check fun x : Nat => fun y : Bool => if not y then x + 1 else x + 2
#check fun (x : Nat) (y : Bool) => if not y then x + 1 else x + 2
#check fun x y => if not y then x + 1 else x + 2   -- fun x y => if (!y) = true then x + 1 else x + 2 : Nat → Bool → Nat
```

Lean 将最后三个例子解释为相同的表达式；在 最后一个表达式中，Lean 从表达式 `if not y then x + 1 else x + 2` 推断出 `x` 和 `y` 的类型。

一些数学上常见的函数运算示例可以用 lambda 抽象来描述：

```lean
def f (n : Nat) : String := toString n
def g (s : String) : Bool := s.length > 0

#check fun x : Nat => x        -- fun x => x : Nat → Nat
#check fun x : Nat => true     -- fun x => true : Nat → Bool
#check fun x : Nat => g (f x)  -- fun x => g (f x) : Nat → Bool
#check fun x => g (f x)        -- fun x => g (f x) : Nat → Bool
```

思考一下这些表达式的含义。表达式 `fun x : Nat => x` 表示 `Nat` 上的恒等函数， 表达式 `fun x : Nat => true` 表示总是返回 `true` 的常数函数， 而 `fun x : Nat => g (f x)` 表示 `f` 和 `g` 的复合。 通常，你可以省略类型注释，让 Lean 为你推断。因此，例如，你 可以写 `fun x => g (f x)` 而不是 `fun x : Nat => g (f x)`。

你可以将函数作为参数传递，通过给它们命名 `f` 和 `g`，你可以在实现中使用这些函数：

```lean
#check fun (g : String → Bool) (f : Nat → String) (x : Nat) => g (f x)
```

你也可以将类型作为参数传递：

```lean
#check fun (α β γ : Type) (g : β → γ) (f : α → β) (x : α) => g (f x)
```

例如，最后一个表达式表示一个函数，它接受 三个类型 `α`、`β` 和 `γ`，以及两个函数 `g : β → γ` 和 `f : α → β`，并返回 `g` 和 `f` 的复合。 （要理解这个函数的类型，需要理解 *依值积*，下面将对此进行解释。）

lambda 表达式的一般形式是 `fun (x : α) => t`，其中 变量 `x` 是一个“绑定变量”：它实际上是一个占位符， 其“作用域”不会超出表达式 `t`。例如， 表达式 `fun (b : β) (x : α) => b` 中的变量 `b` 与前面声明的常量 `b` 没有任何关系。事实上， 该表达式表示的函数与 `fun (u : β) (z : α) => u` 相同。

形式上，除了绑定变量的重命名之外都相同的表达式被称为 *alpha 等价*，并且被认为是“相同的”。Lean 识别这种等价性。

注意，将项 `t : α → β` 应用于项 `s : α` 会产生 表达式 `t s : β`。回到前面的例子， 为了清晰起见重命名绑定变量，请注意以下表达式的类型：

```lean
#check (fun x : Nat => x) 1     -- (fun x => x) 1 : Nat
#check (fun x : Nat => true) 1  -- (fun x => true) 1 : Bool

def f (n : Nat) : String := toString n
def g (s : String) : Bool := s.length > 0

#check
  (fun (α β γ : Type) (u : β → γ) (v : α → β) (x : α) => u (v x)) Nat String Bool g f 0
```

正如预期的那样，表达式 `(fun x : Nat =>  x) 1` 具有类型 `Nat`。 事实上，更进一步：将表达式 `(fun x : Nat => x)` 应用于 `1` 应该“返回”值 `1`。确实如此：

```lean
#eval (fun x : Nat => x) 1     -- 1
#eval (fun x : Nat => true) 1  -- true
```

稍后你将看到这些项是如何求值的。现在，请注意 这是依值类型论的一个重要特征：每个项都有 计算行为，并支持 *规范化* 的概念。原则上， 归约为相同值的两个项被称为 *定义相等*。它们被 Lean 的类型检查器认为是“相同的”， 并且 Lean 尽最大努力识别和支持这些标识。

Lean 是一门完整的编程语言。它有一个编译器，可以 生成二进制可执行文件和一个交互式解释器。你可以 使用命令 `#eval` 来执行表达式，这是 测试函数的首选方法。

## 定义 {#definitions}

回想一下，`def` 关键字提供了声明新命名对象的一种重要方式。

```lean
def double (x : Nat) : Nat :=
  x + x
```

如果你知道函数在其他编程语言中是如何工作的，这看起来可能会更熟悉。 名称 `double` 被定义为一个函数，它接受一个类型为 `Nat` 的输入参数 `x`， 调用的结果是 `x + x`，所以它返回类型 `Nat`。 然后你可以使用以下方式调用此函数：

```lean
def double (x : Nat) : Nat :=
 x + x
-----
#eval double 3    -- 6
```

在这种情况下，你可以将 `def` 视为一种命名的 `fun`。 以下产生相同的结果：

```lean
def double : Nat → Nat :=
  fun x => x + x

#eval double 3    -- 6
```

当 Lean 有足够的信息来推断类型时，你可以省略类型声明。 类型推断是 Lean 的重要组成部分：

```lean
def double :=
  fun (x : Nat) => x + x
```

定义的一般形式是 `def foo : α := bar`，其中 `α` 是表达式 `bar` 返回的类型。Lean 通常可以 推断类型 `α`，但显式写出它通常是一个好主意。 这阐明了你的意图，如果定义的右侧没有匹配的类型，Lean 将标记错误。

右侧 `bar` 可以是任何表达式，不仅仅是 lambda。 所以 `def` 也可以用来简单地命名一个值，如下所示：

```lean
def pi := 3.141592654
```

`def` 可以接受多个输入参数。让我们创建一个 将两个自然数相加的函数：

```lean
def add (x y : Nat) :=
  x + y

#eval add 3 2               -- 5
```

参数列表可以像这样分开：

```lean
def double (x : Nat) : Nat :=
  x + x
-----
def add (x : Nat) (y : Nat) :=
  x + y

#eval add (double 3) (7 + 9)  -- 22
```

注意这里我们调用了 `double` 函数来创建 `add` 的第一个参数。

你可以在 `def` 中使用其他更有趣的表达式：

```lean
def greater (x y : Nat) :=
  if x > y then x
  else y
```

你大概能猜到这个函数会做什么。

你也可以定义一个接受另一个函数作为输入的函数。 下面的代码调用给定的函数两次，将第一次调用的输出传递给第二次：

```lean
def double (x : Nat) : Nat :=
 x + x
-----
def doTwice (f : Nat → Nat) (x : Nat) : Nat :=
  f (f x)

#eval doTwice double 2   -- 8
```

现在稍微抽象一点，你也可以指定像类型参数一样的参数：

```lean
def compose (α β γ : Type) (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)
```

这意味着 `compose` 是一个接受任意两个函数作为输入参数的函数， 只要这些函数每个只接受一个输入。 类型代数 `β → γ` 和 `α → β` 意味着要求 第二个函数的输出类型必须与第一个函数的输入类型匹配，否则 这两个函数将无法组合。

`compose` 还接受一个类型为 `α` 的第 3 个参数， 它使用该参数来调用第二个函数（局部命名为 `f`），并将 该函数的结果（类型为 `β`）作为输入传递给 第一个函数（局部命名为 `g`）。第一个函数返回类型 `γ`，所以这也是 `compose` 函数的返回类型。

`compose` 也非常通用，因为它适用于任何类型 `α β γ`。这意味着 `compose` 几乎可以组合任何 2 个函数， 只要它们每个都接受一个参数，并且只要第二个函数的输出类型与第一个函数的输入类型匹配。例如：

```lean
def compose (α β γ : Type) (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)
def double (x : Nat) : Nat :=
  x + x
-----
def square (x : Nat) : Nat :=
  x * x

#eval compose Nat Nat Nat double square 3  -- 18
```

## 局部定义 {#local-definitions}

Lean 还允许你使用 `let` 关键字引入“局部”定义。 表达式 `let a := t1; t2` 在定义上等于 将 `t2` 中出现的每个 `a` 替换为 `t1` 的结果。

```lean
#check let y := 2 + 2; y * y   -- let y := 2 + 2; y * y : Nat
#eval  let y := 2 + 2; y * y   -- 16

def twice_double (x : Nat) : Nat :=
  let y := x + x; y * y

#eval twice_double 2   -- 16
```

这里，`twice_double x` 在定义上等于项 `(x + x) * (x + x)`。

你可以通过链接 `let` 语句来组合多个赋值：

```lean
#check let y := 2 + 2; let z := y + y; z * z
#eval  let y := 2 + 2; let z := y + y; z * z   -- 64
```

当使用换行符时，可以省略 `;`。

```lean
def t (x : Nat) : Nat :=
  let y := x + x
  y * y
```

注意，表达式 `let a := t1; t2` 的含义与 `(fun a => t2) t1` 的含义非常相似，但两者并不相同。 在第一个表达式中，你应该将 `t2` 中出现的每个 `a` 视为 `t1` 的语法缩写。 在第二个表达式中，`a` 是一个变量，表达式 `fun a => t2` 必须独立于 `a` 的值而有意义。 `let` 构造是一种更强的缩写手段，有些形式为 `let a := t1; t2` 的表达式不能表示为 `(fun a => t2) t1`。 作为一个练习，试着理解为什么下面 `foo` 的定义可以通过类型检查，而 `bar` 的定义却不能。

```lean
def foo := let a := Nat; fun x : a => x + 2
```

## 变量和小节 {#variables-and-sections}

考虑下面这三个函数定义：

```lean
def compose (α β γ : Type) (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)

def doTwice (α : Type) (h : α → α) (x : α) : α :=
  h (h x)

def doThrice (α : Type) (h : α → α) (x : α) : α :=
  h (h (h x))
```

Lean 提供 `variable` 指令来让这些声明变得紧凑：

```lean
variable (α β γ : Type)

def compose (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)

def doTwice (h : α → α) (x : α) : α :=
  h (h x)

def doThrice (h : α → α) (x : α) : α :=
  h (h (h x))
```

你可以声明任意类型的变量，不只是 `Type` 类型：

```lean
variable (α β γ : Type)
variable (g : β → γ) (f : α → β) (h : α → α)
variable (x : α)

def compose := g (f x)
def doTwice := h (h x)
def doThrice := h (h (h x))

#print compose
#print doTwice
#print doThrice
```

输出结果表明所有三组定义具有完全相同的效果。

`variable` 命令指示 Lean 将声明的变量作为绑定变量插入定义中，这些定义通过名称引用它们。 Lean 足够聪明，它能找出定义中显式或隐式使用哪些变量。 因此在写定义时，你可以将 `α`、`β`、`γ`、`g`、`f`、`h` 和 `x` 视为固定的对象， 并让 Lean 自动抽象这些定义。

当以这种方式声明时，变量将一直保持存在，直到所处理的文件结束。 然而，有时需要限制变量的作用范围。Lean 提供了小节标记 `section` 来实现这个目的：

```lean
section useful
  variable (α β γ : Type)
  variable (g : β → γ) (f : α → β) (h : α → α)
  variable (x : α)

  def compose := g (f x)
  def doTwice := h (h x)
  def doThrice := h (h (h x))
end useful
```

当一个小节结束后，变量不再发挥作用。

你不需要缩进一个小节中的行。你也不需要命名一个小节，也就是说，你可以使用一个匿名的 `section` / `end` 对。但是，如果你确实命名了一个小节，你必须使用相同的名字关闭它。 小节也可以嵌套，这允许你逐步增加声明新变量。

## 命名空间 {#namespaces}

Lean 可以让你把定义放进一个嵌套的、层次化的 *命名空间*（*namespaces*）里：

```lean
namespace Foo
  def a : Nat := 5
  def f (x : Nat) : Nat := x + 7

  def fa : Nat := f a
  def ffa : Nat := f (f a)

  #check a
  #check f
  #check fa
  #check ffa
  #check Foo.fa
end Foo

-- #check a  -- error
-- #check f  -- error
#check Foo.a
#check Foo.f
#check Foo.fa
#check Foo.ffa

open Foo

#check a
#check f
#check fa
#check Foo.fa
```

当你声明你在命名空间 `Foo` 中工作时，你声明的每个标识符都有一个前缀 “`Foo.`” 的全名。 在命名空间中，可以通过较短的名称引用标识符，但是关闭命名空间后，必须使用较长的名称。 与 `section` 不同，命名空间需要一个名称。只有一个匿名命名空间在根级别上。

`open` 命令使你可以在当前使用较短的名称。通常，当你导入一个模块时， 你会想打开它包含的一个或多个命名空间，以访问短标识符。 但是，有时你希望将这些信息保留在一个完全限定的名称中，例如，当它们与你想要使用的另一个命名空间中的标识符冲突时。 因此，命名空间为你提供了一种在工作环境中管理名称的方法。

例如，Lean 把和列表相关的定义和定理都放在了命名空间 `List` 之中。

```lean
#check List.nil
#check List.cons
#check List.map
```

命令 `open List` 允许你使用短一点的名字：

```lean
open List

#check nil
#check cons
#check map
```

像小节一样，命名空间也是可以嵌套的：

```lean
namespace Foo
  def a : Nat := 5
  def f (x : Nat) : Nat := x + 7

  def fa : Nat := f a

  namespace Bar
    def ffa : Nat := f (f a)

    #check fa
    #check ffa
  end Bar

  #check fa
  #check Bar.ffa
end Foo

#check Foo.fa
#check Foo.Bar.ffa

open Foo

#check fa
#check Bar.ffa
```

关闭的命名空间可以之后重新打开，甚至是在另一个文件里：

```lean
namespace Foo
  def a : Nat := 5
  def f (x : Nat) : Nat := x + 7

  def fa : Nat := f a
end Foo

#check Foo.a
#check Foo.f

namespace Foo
  def ffa : Nat := f (f a)
end Foo
```

与小节一样，嵌套的名称空间必须按照打开的顺序关闭。命名空间和小节有不同的用途： 命名空间组织数据，小节声明变量，以便在定义中插入。 小节对于分隔 `set_option` 和 `open` 等命令的范围也很有用。

然而，在许多方面，`namespace`` ... ``end` 结构块和 `section`` ... ``end` 表现出来的特征是一样的。 尤其是你在命名空间中使用 `variable` 命令时，它的作用范围被限制在命名空间里。 类似地，如果你在命名空间中使用 `open` 命令，它的效果在命名空间关闭后消失。

## 依值类型论“依赖”着什么？ {#what-makes-dependent-type-theory-dependent}

简单地说，类型可以依赖于参数。你已经看到了一个很好的例子：类型 `List α` 依赖于 参数 `α`，而这种依赖性是区分 `List Nat` 和 `List Bool` 的关键。 另一个例子，考虑类型 `Vector α n`，即长度为 `n` 的 `α` 元素的向量类型。 这个类型取决于 *两个* 参数：向量中元素的类型 (`α : Type`) 和向量的长度 `n : Nat`。

假设你希望编写一个函数 `cons`，它在列表的开头插入一个新 元素。`cons` 应该有什么类型？这样的 函数是 *多态的*（polymorphic）：你期望 `Nat`，`Bool` 或任意类型 `α` 的 `cons` 函数表现相同的方式。 因此，将类型作为 `cons` 的第一个参数是有意义的， 因此对于任何类型 `α`，`cons α` 是类型 `α` 列表的插入 函数。换句话说，对于每个 `α`， `cons α` 是将元素 `a : α` 插入列表 `as : List α` 的函数，并返回一个新的列表，因此有 `cons α a as : List α`。

很明显，`cons α` 应该具有类型 `α → List α → List α`。 但是 `cons` 应该具有什么类型？初步猜测可能是 `Type → α → List α → List α`，但是仔细一想，这个类型表达式没有 意义：表达式中的 `α` 没有任何所指， 而它应该指的是类型为 `Type` 的参数。换句话说， *假设* `α : Type` 是函数的第一个参数， 接下来的两个元素的类型是 `α` 和 `List α`。这些 类型取决于第一个参数 `α`。

```lean
def cons (α : Type) (a : α) (as : List α) : List α :=
  List.cons a as

#check cons Nat        -- cons Nat : Nat → List Nat → List Nat
#check cons Bool       -- cons Bool : Bool → List Bool → List Bool
#check cons            -- cons (α : Type) (a : α) (as : List α) : List α
```

这就是 *依值函数类型*，或者 **依值箭头类型** 的一个例子。给定 `α : Type` 和 `β : α → Type`，把 `β` 考虑成 `α` 之上的类型族，也就是说，对于每个 `a : α` 都有类型 `β a`。在这种情况下，类型 `(a : α) → β a` 表示 具有如下性质的函数 `f` 的类型：对于每个 `a : α`，`f a` 是 `β a` 的一个元素。换句话说，`f` 返回值的类型 取决于其输入。

注意，`(a : α) → β` 对于任意表达式 `β : Type` 都有意义。 当 `β` 的值依赖于 `a`（例如，在前一段的表达式 `β a`）， `(a : α) → β` 表示一个依值函数类型。当 `β` 不 依赖于 `a`，`(a : α) → β` 与类型 `α → β` 无异。实际上，在依值类型论（以及 Lean）中，`α → β` 表达的意思就是当 `β` 的值不依赖于 `a` 时的 `(a : α) → β`。

回到列表的例子，你可以使用命令 `#check` 来 检查下列 `List` 函数的类型。`@` 符号 以及圆括号和花括号之间的区别将在稍后解释。

```lean
#check @List.cons    -- @List.cons : {α : Type u_1} → α → List α → List α
#check @List.nil     -- @List.nil : {α : Type u_1} → List α
#check @List.length  -- @List.length : {α : Type u_1} → List α → Nat
#check @List.append  -- @List.append : {α : Type u_1} → List α → List α → List α
```

就像依值函数类型 `(a : α) → β a` 通过允许 `β` 依赖 `a` 从而推广了函数类型 `α → β`，依值笛卡尔积类型 `(a : α) × β a` 同样推广了 笛卡尔积 `α × β`。依值积 类型又称为 *sigma* 类型，可写成 `Σ a : α, β a`。你可以用 `⟨a, b⟩` 或者 `Sigma.mk a b` 来创建 依值对。`⟨` 和 `⟩` 符号可以用 `\langle` 和 `\rangle` 或者 `\<` 和 `\>` 来输入。

```lean
universe u v

def f (α : Type u) (β : α → Type v) (a : α) (b : β a) : (a : α) × β a :=
  ⟨a, b⟩

def g (α : Type u) (β : α → Type v) (a : α) (b : β a) : Σ a : α, β a :=
  Sigma.mk a b

def h1 (x : Nat) : Nat :=
  (f Type (fun α => α) Nat x).2

#eval h1 5 -- 5

def h2 (x : Nat) : Nat :=
  (g Type (fun α => α) Nat x).2

#eval h2 5 -- 5
```

上面的函数 `f` 和 `g` 表示相同的函数。

## 隐参数 {#implicit-arguments}

假设我们有一个列表的实现如下：

```lean
universe u
def Lst (α : Type u) : Type u := List α
def Lst.cons (α : Type u) (a : α) (as : Lst α) : Lst α := List.cons a as
def Lst.nil (α : Type u) : Lst α := List.nil
def Lst.append (α : Type u) (as bs : Lst α) : Lst α := List.append as bs
-----
#check Lst          -- Lst.{u} (α : Type u) : Type u
#check Lst.cons     -- Lst.cons.{u} (α : Type u) (a : α) (as : Lst α) : Lst α
#check Lst.nil      -- Lst.nil.{u} (α : Type u) : Lst α
#check Lst.append   -- Lst.append.{u} (α : Type u) (as bs : Lst α) : Lst α
```

然后，你可以建立一个 `Nat` 列表如下：

```lean
universe u
def Lst (α : Type u) : Type u := List α
def Lst.cons (α : Type u) (a : α) (as : Lst α) : Lst α := List.cons a as
def Lst.nil (α : Type u) : Lst α := List.nil
def Lst.append (α : Type u) (as bs : Lst α) : Lst α := List.append as bs
-----
#check Lst.cons Nat 0 (Lst.nil Nat)

def as : Lst Nat := Lst.nil Nat
def bs : Lst Nat := Lst.cons Nat 5 (Lst.nil Nat)

#check Lst.append Nat as bs
```

由于构造子对类型是多态的，我们需要重复插入 类型 `Nat` 作为一个参数。但是这个信息是 多余的：我们可以推断表达式 `Lst.cons Nat 5 (Lst.nil Nat)` 中参数 `α` 的类型， 这是通过第二个参数 `5` 的类型是 `Nat` 来实现的。类似地，我们可以推断 `Lst.nil Nat` 中参数的类型， 不是通过表达式中的其他任何东西，而是通过它作为函数 `Lst.cons` 的一个参数， 且这个函数在这个位置需要接收的是一个具有 `Lst α` 类型的参数来实现的。

这是依值类型论的一个主要特征：项包含大量 信息，而且通常可以从上下文推断出一些信息。 在 Lean 中，我们使用下划线 `_` 来指定 系统应该自动填写信息。这就是所谓的“隐参数”。

```lean
universe u
def Lst (α : Type u) : Type u := List α
def Lst.cons (α : Type u) (a : α) (as : Lst α) : Lst α := List.cons a as
def Lst.nil (α : Type u) : Lst α := List.nil
def Lst.append (α : Type u) (as bs : Lst α) : Lst α := List.append as bs
#check Lst
#check Lst.cons
#check Lst.nil
#check Lst.append
-----
#check Lst.cons _ 0 (Lst.nil _)

def as : Lst Nat := Lst.nil _
def bs : Lst Nat := Lst.cons _ 5 (Lst.nil _)

#check Lst.append _ as bs -- Lst.append Nat as bs : Lst Nat
```

然而，敲这么多下划线仍然很繁琐。当一个 函数接受一个通常可以从上下文推断出来的参数时， Lean 允许你指定该参数在默认情况下应该保持隐式。 这是通过将参数放入花括号来实现的，如下所示：

```lean
universe u
def Lst (α : Type u) : Type u := List α

def Lst.cons {α : Type u} (a : α) (as : Lst α) : Lst α := List.cons a as
def Lst.nil {α : Type u} : Lst α := List.nil
def Lst.append {α : Type u} (as bs : Lst α) : Lst α := List.append as bs

#check Lst.cons 0 Lst.nil

def as : Lst Nat := Lst.nil
def bs : Lst Nat := Lst.cons 5 Lst.nil

#check Lst.append as bs
```

唯一改变的是变量声明中 `α : Type u` 周围的花括号。我们也可以在函数 定义中使用这个技巧：

```lean
universe u
def ident {α : Type u} (x : α) := x
```

检查 `ident` 的类型需要将其用括号括起来，以避免显示其签名：

```lean
universe u
def ident {α : Type u} (x : α) := x
---------
#check (ident)       -- ident : ?m.22 → ?m.22
#check ident 1       -- ident 1 : Nat
#check ident "hello" -- ident "hello" : String
#check @ident        -- @ident : {α : Type u_1} → α → α
```

这使得 `ident` 的第一个参数是隐式的。从符号上讲， 这隐藏了类型的说明，使它看起来好像 `ident` 只是接受任何类型的参数。事实上，函数 `id` 在标准库中就是以这种方式定义的。我们在这里 选择一个非传统的名字只是为了避免名字的冲突。

`variable` 命令也可以用这种技巧来来把变量变成隐式的：

```lean
universe u

section
  variable {α : Type u}
  variable (x : α)
  def ident := x
end

#check ident
#check ident 4
#check ident "hello"
```

此处定义的 `ident` 和上面那个效果是一样的。

Lean 有非常复杂的机制来实例化隐参数， 我们将看到它们可以用来推断函数类型、 谓词，甚至证明。实例化这些 “洞”或“占位符”的过程通常被称为 *详译（Elaboration）*。隐参数的存在意味着有时 可能没有足够的信息来精确地确定表达式的含义。 像 `id` 或 `List.nil` 这样的表达式被认为是 *多态的*， 因为它可以在不同的上下文中具有不同的含义。

可以通过写 `(e : T)` 来指定表达式 `e` 的类型 `T`。 这就指导 Lean 的详译器在试图解决隐式 参数时使用值 `T` 作为 `e` 的类型。 在下面的第二个例子中，这种机制用于 指定表达式 `id` 和 `List.nil` 所需的类型：

```lean
#check (List.nil)             -- [] : List ?m.2
#check (id)                   -- id : ?m.1 → ?m.1

#check (List.nil : List Nat)  -- [] : List Nat
#check (id : Nat → Nat)       -- id : Nat → Nat
```

Lean 中数字是重载的，但是当数字的类型不能 被推断时，Lean 默认假设它是一个自然数。因此， 下面的前两个 `#check` 命令中的表达式以同样的方式进行了 详译，而第三个 `#check` 命令 将 `2` 解释为整数。

```lean
#check 2            -- 2 : Nat
#check (2 : Nat)    -- 2 : Nat
#check (2 : Int)    -- 2 : Int
```

然而，有时我们可能会发现自己处于这样一种情况：我们已经 声明了函数的参数是隐式的，但现在想 显式地提供参数。如果 `foo` 是有隐参数的函数， 符号 `@foo` 表示所有参数都是显式的该函数。

```lean
#check @id        -- @id : {α : Sort u_1} → α → α
#check @id Nat    -- id : Nat → Nat
#check @id Bool   -- id : Bool → Bool

#check @id Nat 1     -- id 1 : Nat
#check @id Bool true -- id true : Bool
```

注意，现在第一个 `#check` 命令给出了 标识符 `id` 的类型，没有插入任何占位符。而且， 输出表明第一个参数是隐式的。
