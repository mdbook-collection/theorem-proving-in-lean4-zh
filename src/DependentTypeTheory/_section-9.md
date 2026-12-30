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
