## 链接实例 {#chaining-instances}

以类型类推断的层面来看，它并不那么令人印象深刻； 它不过是一种为精细器存储实例列表的机制，用于在查询表中查找。 类型类推断变得强大的原因在于，它能够“链接（Chain）”实例。也就是说， 实例声明本身可以依赖类型类的隐式实例。 这导致类推断递归地通过实例进行链接，并在必要时回溯，就像 Prolog 中的搜索一样。

```lean
instance [Inhabited α] [Inhabited β] : Inhabited (α × β) where
  default := (default, default)
```

将它添加到先前的实例声明后，类型类实例就能推导了，例如 `Nat × Bool` 的默认元素为：

```lean
namespace Ex
class Inhabited (α : Type u) where
 default : α
instance : Inhabited Bool where
 default := true
instance : Inhabited Nat where
 default := 0
opaque default [Inhabited α] : α :=
 Inhabited.default
------
instance [Inhabited α] [Inhabited β] : Inhabited (α × β) where
  default := (default, default)

#eval (default : Nat × Bool) -- (0, true)
------
end Ex
```

与此类似，我们可以使用合适的常量函数使其居留到类型函数中：

```lean
instance [Inhabited β] : Inhabited (α → β) where
  default := fun _ => default
```

作为练习，请尝试为其他类型定义默认实例，例如 `List` 和 `Sum` 类型。

```lean
#print inferInstance
```
