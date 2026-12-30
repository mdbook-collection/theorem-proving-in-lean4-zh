## 对象 {#objects}

我们一直在使用构造子创建结构体类型的元素。对于包含许多字段的结构，这通常是不方便的，因为我们必须记住字段定义的顺序。 因此，Lean 为定义结构体类型的元素提供了以下替代符号。

```text
    { (<field-name> := <expr>)* : structure-type }
    or
    { (<field-name> := <expr>)* }

```

只要可以从期望的类型推断出结构体的名称，后缀 `: structure-type` 就可以省略。例如，我们使用这种表示法来定义“Point”。 字段的指定顺序无关紧要，因此下面的所有表达式定义相同的 Point。

```lean
structure Point (α : Type u) where
  x : α
  y : α

#check { x := 10, y := 20 : Point Nat }  -- { x := 10, y := 20 } : Point Nat

#check { y := 20, x := 10 : Point _ } -- { x := 10, y := 20 } : Point Nat

#check ({ x := 10, y := 20 } : Point Nat) -- { x := 10, y := 20 } : Point Nat

example : Point Nat :=
  { y := 20, x := 10 }
```

可以使用花括号将字段标记为隐式。隐式字段将成为构造子的隐式参数。

如果一个字段的值没有指定，Lean 会尝试推断它。如果不能推断出未指定的字段，Lean 会标记一个错误，表明相应的占位符无法合成。

```lean
structure MyStruct where
    {α : Type u}
    {β : Type v}
    a : α
    b : β

#check { a := 10, b := true : MyStruct }
```

**记录更新（Record update）** 是另一个常见的操作，相当于通过修改旧记录中的一个或多个字段的值来创建一个新的记录对象。 通过在字段赋值之前添加注释 `s ``with`，Lean 允许您指定记录规范中未赋值的字段，该字段应从之前定义的结构对象 `s` 中获取。 如果提供了多个记录对象，那么将按顺序访问它们，直到 Lean 找到一个包含未指定字段的记录对象。 如果在访问了所有对象之后仍未指定任何字段名，Lean 将引发错误。

```lean
structure Point (α : Type u) where
  x : α
  y : α
deriving Repr

def p : Point Nat :=
  { x := 1, y := 2 }

#eval { p with y := 3 }  -- { x := 1, y := 3 }

#eval { p with x := 4 }  -- { x := 4, y := 2 }

structure Point3 (α : Type u) where
  x : α
  y : α
  z : α

def q : Point3 Nat :=
  { x := 5, y := 5, z := 5 }

def r : Point3 Nat :=
  { p, q with x := 6 }

example : r.x = 6 := rfl
example : r.y = 2 := rfl
example : r.z = 5 := rfl
```
