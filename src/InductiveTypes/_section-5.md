## 其他递归数据类型 {#other-recursive-data-types}

让我们考虑更多归纳定义类型的例子。对于任何类型 `α`，库中定义了 `α` 元素的列表类型 `List α`。

```lean
namespace Hidden
------
inductive List (α : Type u) where
  | nil  : List α
  | cons (h : α) (t : List α) : List α

namespace List

def append (as bs : List α) : List α :=
  match as with
  | nil       => bs
  | cons a as => cons a (append as bs)

theorem nil_append (as : List α) : append nil as = as :=
  rfl

theorem cons_append (a : α) (as bs : List α) :
    append (cons a as) bs = cons a (append as bs) :=
  rfl

end List
-------
end Hidden
```

`α` 类型的元素列表，要么是空列表 `nil`，要么是一个元素 `h : α`，后面是一个列表 `t : List α`。 第一个元素 `h`，通常被称为列表的“头”，剩余部分 `t`，被称为“尾”。

作为一个练习，请证明以下内容：

```lean
namespace Hidden
inductive List (α : Type u) where
| nil  : List α
| cons : α → List α → List α
namespace List
def append (as bs : List α) : List α :=
 match as with
 | nil       => bs
 | cons a as => cons a (append as bs)
theorem nil_append (as : List α) : append nil as = as :=
 rfl
theorem cons_append (a : α) (as bs : List α)
                    : append (cons a as) bs = cons a (append as bs) :=
 rfl
------
theorem append_nil (as : List α) :
    append as nil = as :=
  sorry

theorem append_assoc (as bs cs : List α) :
    append (append as bs) cs = append as (append bs cs) :=
  sorry
-------
end List
end Hidden
```

还可以尝试定义函数 `length : {α : Type u} → List α → Nat`，返回一个列表的长度，并证明它的行为符合预期（例如，`length (append as bs) = length as + length bs`）。

另一个例子，我们可以定义二叉树的类型：

```lean
inductive BinaryTree where
  | leaf : BinaryTree
  | node : BinaryTree → BinaryTree → BinaryTree
```

事实上，我们甚至可以定义可数多叉树的类型：

```lean
inductive CBTree where
  | leaf : CBTree
  | sup : (Nat → CBTree) → CBTree

namespace CBTree

def succ (t : CBTree) : CBTree :=
  sup (fun _ => t)

def toCBTree : Nat → CBTree
  | 0 => leaf
  | n+1 => succ (toCBTree n)

def omega : CBTree :=
  sup toCBTree

end CBTree
```
