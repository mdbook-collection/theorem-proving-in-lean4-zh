## 命名空间（续） {#more-on-namespaces}

在 Lean 中，标识符是由层次化的 *名称* 给出的，如 `Foo.Bar.baz`。 我们在 命名空间 一节中看到，Lean 提供了处理分层名称的机制。 命令 `namespace`` Foo` 导致 `Foo` 被添加到每个定义和定理的名称中，直到遇到 `end`` Foo`。 命令 `open`` Foo` 然后为以 `Foo` 开头的定义和定理创建临时的 *别名* 。

```lean
namespace Foo
def bar : Nat := 1
end Foo

open Foo

#check bar

#check Foo.bar
```

下面的定义

```lean
def Foo.bar : Nat := 1
```

被看成一个宏，展开成

```lean
namespace Foo
def bar : Nat := 1
end Foo
```

尽管定理和定义的名称必须是唯一的，但标识它们的别名却不是。当我们打开一个命名空间时，一个标识符可能是模糊的。 Lean 试图使用类型信息来消除上下文中的含义，但你总是可以通过给出全名来消除歧义。 为此，字符串 `_root_` 是对空前缀的明确表述。

```lean
def String.add (a b : String) : String :=
  a ++ b

def Bool.add (a b : Bool) : Bool :=
  a != b

def add (α β : Type) : Type := Sum α β

open Bool
open String

-- This reference is ambiguous:
-- #check add

#check String.add           -- String.add (a b : String) : String

#check Bool.add             -- Bool.add (a b : Bool) : Bool

#check _root_.add           -- _root_.add (α β : Type) : Type

#check add "hello" "world"  -- "hello".add "world" : String

#check add true false       -- true.add false : Bool

#check add Nat Nat          -- _root_.add Nat Nat : Type
```

我们可以通过使用 `protected` 关键字来阻止创建较短的别名：

```lean
protected def Foo.bar : Nat := 1

open Foo

/-- error: Unknown identifier `bar` -/
#guard_msgs in
#check bar -- error

#check Foo.bar
```

这通常用于像 `Nat.rec` 和 `Nat.recOn` 这样的名称，以防止普通名称的重载。

`open` 命令允许变体。命令

```lean
open Nat (succ zero gcd)

#check zero     -- Nat.zero : Nat

#eval gcd 15 6  -- 3
```

仅对列出的标识符创建了别名。命令

```lean
open Nat hiding succ gcd

#check zero     -- Nat.zero : Nat

/-- error: Unknown identifier `gcd` -/
#guard_msgs in
#eval gcd 15 6  -- error

#eval Nat.gcd 15 6  -- 3
```

给 `Nat` 命名空间中 *除了* 被列出的标识符都创建了别名。

```lean
open Nat renaming mul → times, add → plus

#eval plus (times 2 2) 3  -- 7
```

将 `Nat.mul` 更名为 `times`，`Nat.add` 更名为 `plus`。

有时，将别名从一个命名空间 `export` 到另一个命名空间，或者导出到顶层是很有用的。命令

```lean
export Nat (succ add sub)
```

在当前命名空间中为 `succ`、`add` 和 `sub` 创建别名， 这样无论何时命名空间被打开，这些别名都可以使用。如果这个命令在名字空间之外使用，那么这些别名会被输出到顶层。
