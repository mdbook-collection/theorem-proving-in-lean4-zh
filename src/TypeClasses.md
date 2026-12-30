# 类型类 {#type-classes}

类型类（Type Class）作为一种原则性方法引入，是为了在函数式编程语言中支持特设多态（Ad-hoc Polymorphism）。 我们首先观察到，如果函数简单地接受特定类型的实现作为参数，然后在其余参数上调用该实现， 则很容易实现特设多态函数（如加法）。例如，假设我们在 Lean 中声明一个结构体来保存加法的实现：

```lean
namespace Ex
------
structure Add (α : Type) where
  add : α → α → α

#check @Add.add -- @Add.add : {α : Type} → Add α → α → α → α
------
end Ex
```

其中方括号表示类型为 `Add α` 的参数是 *实例隐式的* ， 即，它应该使用类型类解析合成。这个版本的 `add` 是 Haskell 项 `add :: Add a => a -> a -> a` 的 Lean 类比。 同样，我们可以通过以下方式注册实例：

```lean
namespace Ex
class Add (α : Type) where
  add : α → α → α
------
instance : Add Nat where
  add := Nat.add

instance : Add Int where
  add := Int.add

instance : Add Float where
  add := Float.add
------
end Ex
```

请注意，`(· + ·)` 是 Lean 中 `fun x y => x + y` 的记法。

```lean
namespace Ex
class Inhabited (a : Type _) where
 default : a
------
instance : Inhabited Bool where
  default := true

instance : Inhabited Nat where
  default := 0

instance : Inhabited Unit where
  default := ()

instance : Inhabited Prop where
  default := True

#eval (Inhabited.default : Nat) -- 0

#eval (Inhabited.default : Bool) -- true
--------
end Ex
```

你可以用 `export` 命令来为 `Inhabited.default` 创建别名 `default`。

{{#include TypeClasses/_section.md}}

{{#include TypeClasses/_tostring.md}}

{{#include TypeClasses/_section-2.md}}

{{#include TypeClasses/_section-3.md}}

{{#include TypeClasses/_section-4.md}}

{{#include TypeClasses/_section-5.md}}

{{#include TypeClasses/_section-6.md}}

{{#include TypeClasses/_section-7.md}}

{{#include TypeClasses/_section-8.md}}

{{#include TypeClasses/_section-9.md}}
