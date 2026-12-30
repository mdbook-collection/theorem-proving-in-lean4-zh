## 隐式 Lambda {#implicit-lambdas}

当表达式的预期类型是等待隐式参数的函数时，阐述器会自动引入相应的 lambda。 例如，`pure` 的类型表明第一个参数是隐式类型 `α`， 但 `ReaderT.pure` 的第一个参数是 reader monad 的上下文类型 `ρ`。 它会自动被 `fun`` {α} => ...` 包围，这允许阐述器正确填充主体中的隐式参数。

```lean
variable (ρ : Type) (m : Type → Type) [Monad m]
------
instance : Monad (ReaderT ρ m) where
  pure := ReaderT.pure
  bind := ReaderT.bind
```

用户可以通过使用 `@` 或编写带有 `{}` 或 `[]` 绑定器注释的 lambda 表达式来禁用隐式 lambda 功能。 这里有几个例子：

```lean
set_option linter.unusedVariables false
namespace Ex2
------
def id1 : {α : Type} → α → α :=
  fun x => x

def listId : List ({α : Type} → α → α) :=
  (fun x => x) :: []

-- In this example, implicit lambda introduction has been disabled because
-- we use `@` before {kw}`fun`
-- 在此示例中，隐式 lambda 引入已被禁用，因为我们在 {kw}`fun` 之前使用了 `@`
def id2 : {α : Type} → α → α :=
  @fun α (x : α) => id1 x

def id3 : {α : Type} → α → α :=
  @fun α x => id1 x

def id4 : {α : Type} → α → α :=
  fun x => id1 x

-- In this example, implicit lambda introduction has been disabled
-- because we used the binder annotation `{...}`
-- 在此示例中，隐式 lambda 引入已被禁用，因为我们使用了绑定器注释 `{...}`
def id5 : {α : Type} → α → α :=
  fun {α} x => id1 x
------
end Ex2
```
