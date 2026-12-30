## 相互递归 {#mutual-recursion}

Lean 也支持相互递归定义。语法类似于相互归纳类型。这里有一个例子：

```lean
mutual
  def even : Nat → Bool
    | 0   => true
    | n+1 => odd n

  def odd : Nat → Bool
    | 0   => false
    | n+1 => even n
end

example : even (a + 1) = odd a := by
  simp [even]

example : odd (a + 1) = even a := by
  simp [odd]

theorem even_eq_not_odd : ∀ a, even a = not (odd a) := by
  intro a; induction a
  . simp [even, odd]
  . simp [even, odd, *]
```

这之所以成为相互定义，是因为 `even` 是根据 `odd` 递归定义的，而 `odd` 是根据 `even` 递归定义的。 在底层，这被编译为单个递归定义。内部定义的函数接受一个和类型的元素作为参数，该元素要么是 `even` 的输入，要么是 `odd` 的输入。 然后它返回适合输入的输出。为了定义该函数，Lean 使用适当的良基度量。 内部细节旨在对用户隐藏；使用此类定义的规范方法是使用 `simp`（或 `unfold`），正如我们在上面所做的那样。

相互递归定义还提供了处理相互和嵌套归纳类型的自然方法。回想一下之前介绍的作为相互归纳谓词的 `Even` 和 `Odd` 的定义。

```lean
mutual
  inductive Even : Nat → Prop where
    | even_zero : Even 0
    | even_succ : ∀ n, Odd n → Even (n + 1)

  inductive Odd : Nat → Prop where
    | odd_succ : ∀ n, Even n → Odd (n + 1)
end
```

构造函数 `even_zero`、`even_succ` 和 `odd_succ` 提供了证明数字是偶数或奇数的积极手段。 我们需要使用归纳类型由这些构造函数生成的事实，才能知道零不是奇数，并且后两个蕴涵是可逆的。 像往常一样，构造函数保存在以定义的类型命名的命名空间中，命令 `open Even Odd` 允许我们更方便地访问它们。

```lean
mutual
 inductive Even : Nat → Prop where
   | even_zero : Even 0
   | even_succ : ∀ n, Odd n → Even (n + 1)
 inductive Odd : Nat → Prop where
   | odd_succ : ∀ n, Even n → Odd (n + 1)
end
------
open Even Odd

theorem not_odd_zero : ¬ Odd 0 :=
  fun h => nomatch h

theorem even_of_odd_succ : ∀ n, Odd (n + 1) → Even n
  | _, odd_succ n h => h

theorem odd_of_even_succ : ∀ n, Even (n + 1) → Odd n
  | _, even_succ n h => h
```

再举一个例子，假设我们使用嵌套归纳类型来归纳定义一组项，使得一个项要么是一个常量（名称由字符串给出），要么是将一个常量应用于常量列表的结果。

```lean
inductive Term where
  | const : String → Term
  | app   : String → List Term → Term
```

然后我们可以使用相互递归定义来计算项中出现的常量数量，以及项列表中出现的数量。

```lean
inductive Term where
 | const : String → Term
 | app   : String → List Term → Term
------
namespace Term

mutual
  def numConsts : Term → Nat
    | const _ => 1
    | app _ cs => numConstsLst cs

  def numConstsLst : List Term → Nat
    | [] => 0
    | c :: cs => numConsts c + numConstsLst cs
end

def sample := app "f" [app "g" [const "x"], const "y"]

#eval numConsts sample

end Term
```

作为最后一个例子，我们定义一个函数 `replaceConst a b e`，它将项 `e` 中的常量 `a` 替换为 `b`，然后证明常量的数量是相同的。 注意，我们的证明使用了相互递归（又名归纳）。

```lean
inductive Term where
 | const : String → Term
 | app   : String → List Term → Term
namespace Term
mutual
 def numConsts : Term → Nat
   | const _ => 1
   | app _ cs => numConstsLst cs
  def numConstsLst : List Term → Nat
   | [] => 0
   | c :: cs => numConsts c + numConstsLst cs
end
------
mutual
  def replaceConst (a b : String) : Term → Term
    | const c => if a == c then const b else const c
    | app f cs => app f (replaceConstLst a b cs)

  def replaceConstLst (a b : String) : List Term → List Term
    | [] => []
    | c :: cs => replaceConst a b c :: replaceConstLst a b cs
end

mutual
  theorem numConsts_replaceConst (a b : String) (e : Term) :
      numConsts (replaceConst a b e) = numConsts e := by
    match e with
    | const c =>
      simp [replaceConst]; split <;> simp [numConsts]
    | app f cs =>
      simp [replaceConst, numConsts, numConsts_replaceConstLst a b cs]

  theorem numConsts_replaceConstLst (a b : String) (es : List Term) :
      numConstsLst (replaceConstLst a b es) = numConstsLst es := by
    match es with
    | [] => simp [replaceConstLst, numConstsLst]
    | c :: cs =>
      simp [replaceConstLst, numConstsLst, numConsts_replaceConst a b c,
            numConsts_replaceConstLst a b cs]
end
```
