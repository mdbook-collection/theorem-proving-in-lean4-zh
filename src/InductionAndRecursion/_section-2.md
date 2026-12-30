## 通配符和重叠模式 {#wildcards-and-overlapping-patterns}

考虑上节的一个例子：

```lean
set_option linter.unusedVariables false
--------
def foo : Nat → Nat → Nat
  | 0,     n     => 0
  | m + 1, 0     => 1
  | m + 1, n + 1 => 2
```

也可以表述成：

```lean
set_option linter.unusedVariables false
--------
def foo : Nat → Nat → Nat
  | 0, n => 0
  | m, 0 => 1
  | m, n => 2
```

在第二种表述中，模式是重叠的；例如，一对参数 `0, 0` 符合所有三种情况。但是 Lean 通过使用第一个适用的方程来处理这种模糊性， 所以在这个例子中，最终结果是一样的。特别是，以下方程在定义上是成立的：

```lean
def foo : Nat → Nat → Nat
  | 0, n => 0
  | m, 0 => 1
  | m, n => 2
------
example : foo 0       0       = 0 := rfl
example : foo 0       (n + 1) = 0 := rfl
example : foo (m + 1) 0       = 1 := rfl
example : foo (m + 1) (n + 1) = 2 := rfl
```

由于不需要 `m` 和 `n` 的值，我们也可以用通配符模式代替。

```lean
def foo : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 1
  | _, _ => 2
```

你可以检查这个 `foo` 的定义是否满足与之前相同的定义特性。

一些函数式编程语言支持 *不完整的模式* 。在这些语言中，解释器对不完整的情况产生一个异常或返回一个任意的值。 我们可以使用 `Inhabited` （含元素的）类型类来模拟任意值的方法。粗略的说，`Inhabited α` 的一个元素是对 `α` 拥有一个元素的见证； 在 类型类一章中，我们将看到 Lean 可以被告知合适的基础类型是含元素的，并且可以自动推断出其他构造类型是含元素的。 在此基础上，标准库提供了一个任意元素 `default`，任何含元素的类型。

我们还可以使用类型 `Option α` 来模拟不完整的模式。我们的想法是对所提供的模式返回 `some a`， 而对不完整的情况使用 `none`。下面的例子演示了这两种方法。

```lean
def f1 : Nat → Nat → Nat
  | 0, _  => 1
  | _, 0  => 2
  | _, _  => default  -- the "incomplete" case

example : f1 0     0     = 1       := rfl
example : f1 0     (a+1) = 1       := rfl
example : f1 (a+1) 0     = 2       := rfl
example : f1 (a+1) (b+1) = default := rfl

def f2 : Nat → Nat → Option Nat
  | 0, _  => some 1
  | _, 0  => some 2
  | _, _  => none     -- the "incomplete" case

example : f2 0     0     = some 1 := rfl
example : f2 0     (a+1) = some 1 := rfl
example : f2 (a+1) 0     = some 2 := rfl
example : f2 (a+1) (b+1) = none   := rfl
```

方程编译器是很智能的。如果你遗漏了以下定义中的任何一种情况，错误信息会告诉你遗漏了哪个。

```lean
def bar : Nat → List Nat → Bool → Nat
  | 0,   _,      false => 0
  | 0,   b :: _, _     => b
  | 0,   [],     true  => 7
  | a+1, [],     false => a
  | a+1, [],     true  => a + 1
  | a+1, b :: _, _     => a + b
```

某些情况也可以用 `if`` ... ``then`` ... ``else` 代替 `casesOn`。

```lean
set_option pp.proofs true
-------
def foo : Char → Nat
  | 'A' => 1
  | 'B' => 2
  | _   => 3

#print foo.match_1
```
